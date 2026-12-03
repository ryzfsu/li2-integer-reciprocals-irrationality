/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082P05U : Rat := ((3816654580506551038613 : Rat) / 2511554252334616622500)
def q11EdgeS002G008082P05LogArgument : Rat := ((14718331323571544658439345549799909016963769 : Rat) / 6307904762420095106171476024053307506250000)
def q11EdgeS002G008082P05AtanArgument : Rat := ((123117889693759710923 : Rat) / 12554942175000000000)
theorem q11EdgeS002G008082P05U_exact : q11EdgeS002G008082X - pinnedEdge 5 = q11EdgeS002G008082P05U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (28 : Int) * 5023108504669233245000) * (2511554252334616622500 : Int) = (3816654580506551038613 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 5) = N3.frac (3816654580506551038613) (2511554252334616622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P05U = N3.frac (3816654580506551038613) (2511554252334616622500) := rfl
  have hInt9 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3816654580506551038613 : Int) * 2511554252334616622500 = (3816654580506551038613 : Int) * 2511554252334616622500 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 5) = q11EdgeS002G008082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P05LogArgument_exact : q11EdgeS002G008082P05U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P05LogArgument := by
  have hBridge1 : q11EdgeS002G008082P05U = N3.frac (3816654580506551038613) (2511554252334616622500) := rfl
  have hInt2 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3816654580506551038613 : Int) * (3816654580506551038613 : Int) * (6307904762420095106171476024053307506250000 : Int) = (14566852186901637083308720549799909016963769 : Int) * 2511554252334616622500 * 2511554252334616622500 := rfl
  have hBridge6 : (q11EdgeS002G008082P05U * q11EdgeS002G008082P05U) = N3.frac (14566852186901637083308720549799909016963769) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05U ^ 2) = (q11EdgeS002G008082P05U * q11EdgeS002G008082P05U) := pow_two q11EdgeS002G008082P05U
  have hBridge8 : (q11EdgeS002G008082P05U ^ 2) = N3.frac (14566852186901637083308720549799909016963769) (6307904762420095106171476024053307506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14566852186901637083308720549799909016963769 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 6307904762420095106171476024053307506250000) * (6307904762420095106171476024053307506250000 : Int) = (14718331323571544658439345549799909016963769 : Int) * 6307904762420095106171476024053307506250000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P05U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (14718331323571544658439345549799909016963769) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P05LogArgument = N3.frac (14718331323571544658439345549799909016963769) (6307904762420095106171476024053307506250000) := rfl
  have hInt23 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14718331323571544658439345549799909016963769 : Int) * 6307904762420095106171476024053307506250000 = (14718331323571544658439345549799909016963769 : Int) * 6307904762420095106171476024053307506250000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P05U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P05AtanArgument_exact : q11EdgeS002G008082P05U / q11EdgeS002G008082Y = q11EdgeS002G008082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P05U = N3.frac (3816654580506551038613) (2511554252334616622500) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12554942175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3816654580506551038613 : Int) * 1004621700933846649 * (12554942175000000000 : Int) = (123117889693759710923 : Int) * 2511554252334616622500 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P05U / q11EdgeS002G008082Y) = N3.frac (123117889693759710923) (12554942175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P05AtanArgument = N3.frac (123117889693759710923) (12554942175000000000) := rfl
  have hInt10 : (12554942175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12554942175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123117889693759710923 : Int) * 12554942175000000000 = (123117889693759710923 : Int) * 12554942175000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P05U / q11EdgeS002G008082Y) = q11EdgeS002G008082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P05LogK : Int := 1
def q11EdgeS002G008082P05LogDown : Rat := ((320688426689 : Rat) / 274877906944)
def q11EdgeS002G008082P05LogUp : Rat := ((1282753706757 : Rat) / 1099511627776)
def q11EdgeS002G008082P05LogY : Rat := ((45810519745 : Rat) / 595566333633)
theorem q11EdgeS002G008082P05LogK_exact : logRed q11EdgeS002G008082P05LogArgument = q11EdgeS002G008082P05LogK := by
  have hBridge1 : q11EdgeS002G008082P05LogArgument = N3.frac (14718331323571544658439345549799909016963769) (6307904762420095106171476024053307506250000) := rfl
  have hInt2 : (6307904762420095106171476024053307506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2712982233682629636465575922608281375319671 : Int) * 14718331323571544658439345549799909016963769 + (6330243225641909227597535453325496800195872 : Int) * 6307904762420095106171476024053307506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P05LogArgument.num = (14718331323571544658439345549799909016963769 : Int) ∧ q11EdgeS002G008082P05LogArgument.den = (6307904762420095106171476024053307506250000 : Nat) := N3.canonical hInt2 (-2712982233682629636465575922608281375319671) (6330243225641909227597535453325496800195872) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14718331323571544658439345549799909016963769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14718331323571544658439345549799909016963769 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14718331323571544658439345549799909016963769 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6307904762420095106171476024053307506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6307904762420095106171476024053307506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6307904762420095106171476024053307506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12615809524840190212342952048106615012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14718331323571544658439345549799909016963769 : Int) * 1 * (12615809524840190212342952048106615012500000 : Int) = (14718331323571544658439345549799909016963769 : Int) * 6307904762420095106171476024053307506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P05LogArgument / pow2z (1 : Int)) = N3.frac (14718331323571544658439345549799909016963769) (12615809524840190212342952048106615012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12615809524840190212342952048106615012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12615809524840190212342952048106615012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14718331323571544658439345549799909016963769 : Int) * 3 ≤ (4 : Int) * 12615809524840190212342952048106615012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6308244128646126874053771543026732999108693 rfl
  have hBridge42 : (q11EdgeS002G008082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12615809524840190212342952048106615012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12615809524840190212342952048106615012499999 rfl
  have hInt45 : (2 : Int) * 12615809524840190212342952048106615012500000 ≤ (14718331323571544658439345549799909016963769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18923374921034253550632132553186497025891307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14718331323571544658439345549799909016963769 : Int) - (Nat.log2 6307904762420095106171476024053307506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G008082P05LogDown_exact : rdn (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK) = q11EdgeS002G008082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogArgument = N3.frac (14718331323571544658439345549799909016963769) (6307904762420095106171476024053307506250000) := rfl
  have hInt10 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12615809524840190212342952048106615012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14718331323571544658439345549799909016963769 : Int) * 1 * (12615809524840190212342952048106615012500000 : Int) = (14718331323571544658439345549799909016963769 : Int) * 6307904762420095106171476024053307506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK) = N3.frac (14718331323571544658439345549799909016963769) (12615809524840190212342952048106615012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12615809524840190212342952048106615012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1282753706756 : Int) * 12615809524840190212342952048106615012500000 ≤ (14718331323571544658439345549799909016963769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10232571988290278004317195570321375956047744 rfl
  have hInt18 : (14718331323571544658439345549799909016963769 : Int) * 1099511627776 < ((1282753706756 : Int)+1) * 12615809524840190212342952048106615012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383237536549912208025756477785239056452255 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK)) = N3.frac (1282753706756) 1099511627776 := root129_rdn_cert (1282753706756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P05LogDown = N3.frac (320688426689) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282753706756 : Int) * 274877906944 = (320688426689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK)) = q11EdgeS002G008082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P05LogUp_exact : rup (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK) = q11EdgeS002G008082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogArgument = N3.frac (14718331323571544658439345549799909016963769) (6307904762420095106171476024053307506250000) := rfl
  have hInt10 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12615809524840190212342952048106615012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14718331323571544658439345549799909016963769 : Int) * 1 * (12615809524840190212342952048106615012500000 : Int) = (14718331323571544658439345549799909016963769 : Int) * 6307904762420095106171476024053307506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK) = N3.frac (14718331323571544658439345549799909016963769) (12615809524840190212342952048106615012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12615809524840190212342952048106615012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1282753706757 : Int)-1) * 12615809524840190212342952048106615012500000 < (14718331323571544658439345549799909016963769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10232571988290278004317195570321375956047743 rfl
  have hInt18 : (14718331323571544658439345549799909016963769 : Int) * 1099511627776 ≤ (1282753706757 : Int) * 12615809524840190212342952048106615012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2383237536549912208025756477785239056452256 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK)) = N3.frac (1282753706757) 1099511627776 := root129_rup_cert (1282753706757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P05LogUp = N3.frac (1282753706757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282753706757 : Int) * 1099511627776 = (1282753706757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P05LogArgument / pow2z q11EdgeS002G008082P05LogK)) = q11EdgeS002G008082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P05LogY_exact : logCoordinate q11EdgeS002G008082P05LogDown = q11EdgeS002G008082P05LogY := by
  have hBridge1 : q11EdgeS002G008082P05LogDown = N3.frac (320688426689) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320688426689 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45810519745 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P05LogDown - (1 : Rat)) = N3.frac (45810519745) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320688426689 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595566333633 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P05LogDown + (1 : Rat)) = N3.frac (595566333633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45810519745 : Int) * 274877906944 * (595566333633 : Int) = (45810519745 : Int) * 274877906944 * (595566333633 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P05LogDown - (1 : Rat)) / (q11EdgeS002G008082P05LogDown + (1 : Rat))) = N3.frac (45810519745) (595566333633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P05LogDown = ((q11EdgeS002G008082P05LogDown - (1 : Rat)) / (q11EdgeS002G008082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P05LogDown = N3.frac (45810519745) (595566333633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt23 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45810519745 : Int) * 595566333633 = (45810519745 : Int) * 595566333633 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P05LogDown = q11EdgeS002G008082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P05LogH0 : Rat := ((144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516 : Rat) / 144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191)
def q11EdgeS002G008082P05LogH1 : Rat := ((135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453 : Rat) / 406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919)
def q11EdgeS002G008082P05LogH2 : Rat := ((1150244790596051487688402714089099565534686532613030740639644504409201696 : Rat) / 5726909415686076077712223792850176656174058997264746013139466863877085355)
def q11EdgeS002G008082P05LogH3 : Rat := ((463442184353129663291060226462865848973450086077 : Rat) / 3229163461970726737527999230238668503083624073839)
def q11EdgeS002G008082P05LogH4 : Rat := ((145206639585235401872252 : Rat) / 1300563945109197512255193)
def q11EdgeS002G008082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P05LogP1 : Rat := ((2098603719307034865025 : Rat) / 354699257757053866978689)
def q11EdgeS002G008082P05LogP2 : Rat := ((4404137570689319980302526464290919968250625 : Rat) / 125811563453404937825766203775532539081180158721)
def q11EdgeS002G008082P05LogP3 : Rat := ((9242539486188456088812015539418067214932176643859282932246890625 : Rat) / 44625268174177216189965380204027350567590070108556462440047793744496769)
def q11EdgeS002G008082P05LogP4 : Rat := ((19396427741557224946479195569850083556792067071951108194663342122006944658022812890625 : Rat) / 15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841)
def q11EdgeS002G008082P05LogP5 : Rat := ((40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625 : Rat) / 5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449)
def q11EdgeS002G008082P05LogP6 : Rat := ((85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625 : Rat) / 1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361)
theorem q11EdgeS002G008082P05LogH6_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 6 0 = q11EdgeS002G008082P05LogH6 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P05LogH5_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 5 1 = q11EdgeS002G008082P05LogH5 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2098603719307034865025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354699257757053866978689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH6)) = q11EdgeS002G008082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 5 0 q11EdgeS002G008082P05LogH6 q11EdgeS002G008082P05LogH5 q11EdgeS002G008082P05LogH6_exact hBridge32
theorem q11EdgeS002G008082P05LogH4_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 4 2 = q11EdgeS002G008082P05LogH4 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH4 = N3.frac (145206639585235401872252) (1300563945109197512255193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3901691835327592536765579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2098603719307034865025 : Int) * (1 : Int) * (3901691835327592536765579 : Int) = (2098603719307034865025 : Int) * 354699257757053866978689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH5) = N3.frac (2098603719307034865025) (3901691835327592536765579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3901691835327592536765579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1300563945109197512255193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3901691835327592536765579 + (2098603719307034865025 : Int) * 9) * (1300563945109197512255193 : Int) = (145206639585235401872252 : Int) * 9 * 3901691835327592536765579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH5)) = N3.frac (145206639585235401872252) (1300563945109197512255193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1300563945109197512255193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1300563945109197512255193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145206639585235401872252 : Int) * 1300563945109197512255193 = (145206639585235401872252 : Int) * 1300563945109197512255193 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH5)) = q11EdgeS002G008082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 4 1 q11EdgeS002G008082P05LogH5 q11EdgeS002G008082P05LogH4 q11EdgeS002G008082P05LogH5_exact hBridge32
theorem q11EdgeS002G008082P05LogH3_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 3 3 = q11EdgeS002G008082P05LogH3 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH3 = N3.frac (463442184353129663291060226462865848973450086077) (3229163461970726737527999230238668503083624073839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P05LogH4 = N3.frac (145206639585235401872252) (1300563945109197512255193) := rfl
  have hInt19 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1300563945109197512255193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461309065995818105361142747176952643297660581977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2098603719307034865025 : Int) * (145206639585235401872252 : Int) * (461309065995818105361142747176952643297660581977 : Int) = (304731193901651132845354183701886525112786300 : Int) * 354699257757053866978689 * 1300563945109197512255193 := rfl
  have hBridge23 : ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH4) = N3.frac (304731193901651132845354183701886525112786300) (461309065995818105361142747176952643297660581977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (461309065995818105361142747176952643297660581977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3229163461970726737527999230238668503083624073839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 461309065995818105361142747176952643297660581977 + (304731193901651132845354183701886525112786300 : Int) * 7) * (3229163461970726737527999230238668503083624073839 : Int) = (463442184353129663291060226462865848973450086077 : Int) * 7 * 461309065995818105361142747176952643297660581977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH4)) = N3.frac (463442184353129663291060226462865848973450086077) (3229163461970726737527999230238668503083624073839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3229163461970726737527999230238668503083624073839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3229163461970726737527999230238668503083624073839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (463442184353129663291060226462865848973450086077 : Int) * 3229163461970726737527999230238668503083624073839 = (463442184353129663291060226462865848973450086077 : Int) * 3229163461970726737527999230238668503083624073839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH4)) = q11EdgeS002G008082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 3 2 q11EdgeS002G008082P05LogH4 q11EdgeS002G008082P05LogH3 q11EdgeS002G008082P05LogH4_exact hBridge32
theorem q11EdgeS002G008082P05LogH2_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 2 4 = q11EdgeS002G008082P05LogH2 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH2 = N3.frac (1150244790596051487688402714089099565534686532613030740639644504409201696) (5726909415686076077712223792850176656174058997264746013139466863877085355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P05LogH3 = N3.frac (463442184353129663291060226462865848973450086077) (3229163461970726737527999230238668503083624073839) := rfl
  have hInt19 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3229163461970726737527999230238668503083624073839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1145381883137215215542444758570035331234811799452949202627893372775417071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2098603719307034865025 : Int) * (463442184353129663291060226462865848973450086077 : Int) * (1145381883137215215542444758570035331234811799452949202627893372775417071 : Int) = (972581491767254429191591103812846859974946632016307602350226326756925 : Int) * 354699257757053866978689 * 3229163461970726737527999230238668503083624073839 := rfl
  have hBridge23 : ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH3) = N3.frac (972581491767254429191591103812846859974946632016307602350226326756925) (1145381883137215215542444758570035331234811799452949202627893372775417071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1145381883137215215542444758570035331234811799452949202627893372775417071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5726909415686076077712223792850176656174058997264746013139466863877085355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1145381883137215215542444758570035331234811799452949202627893372775417071 + (972581491767254429191591103812846859974946632016307602350226326756925 : Int) * 5) * (5726909415686076077712223792850176656174058997264746013139466863877085355 : Int) = (1150244790596051487688402714089099565534686532613030740639644504409201696 : Int) * 5 * 1145381883137215215542444758570035331234811799452949202627893372775417071 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH3)) = N3.frac (1150244790596051487688402714089099565534686532613030740639644504409201696) (5726909415686076077712223792850176656174058997264746013139466863877085355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5726909415686076077712223792850176656174058997264746013139466863877085355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5726909415686076077712223792850176656174058997264746013139466863877085355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1150244790596051487688402714089099565534686532613030740639644504409201696 : Int) * 5726909415686076077712223792850176656174058997264746013139466863877085355 = (1150244790596051487688402714089099565534686532613030740639644504409201696 : Int) * 5726909415686076077712223792850176656174058997264746013139466863877085355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH3)) = q11EdgeS002G008082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 2 3 q11EdgeS002G008082P05LogH3 q11EdgeS002G008082P05LogH2 q11EdgeS002G008082P05LogH3_exact hBridge32
theorem q11EdgeS002G008082P05LogH1_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 1 5 = q11EdgeS002G008082P05LogH1 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH1 = N3.frac (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453) (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P05LogH2 = N3.frac (1150244790596051487688402714089099565534686532613030740639644504409201696) (5726909415686076077712223792850176656174058997264746013139466863877085355) := rfl
  have hInt19 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5726909415686076077712223792850176656174058997264746013139466863877085355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2098603719307034865025 : Int) * (1150244790596051487688402714089099565534686532613030740639644504409201696 : Int) * (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) = (482781599131683026560946541355487444434113546353729944332841909959906321924393936819872216480 : Int) * 354699257757053866978689 * 5726909415686076077712223792850176656174058997264746013139466863877085355 := rfl
  have hBridge23 : ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH2) = N3.frac (482781599131683026560946541355487444434113546353729944332841909959906321924393936819872216480) (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 + (482781599131683026560946541355487444434113546353729944332841909959906321924393936819872216480 : Int) * 3) * (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) = (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453 : Int) * 3 * 406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH2)) = N3.frac (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453) (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453 : Int) * 406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 = (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453 : Int) * 406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH2)) = q11EdgeS002G008082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 1 4 q11EdgeS002G008082P05LogH2 q11EdgeS002G008082P05LogH1 q11EdgeS002G008082P05LogH2_exact hBridge32
theorem q11EdgeS002G008082P05LogH0_exact : hsum (q11EdgeS002G008082P05LogY ^ 2) 0 6 = q11EdgeS002G008082P05LogH0 := by
  have hBridge1 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt2 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge6 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge8 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P05LogH0 = N3.frac (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516) (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P05LogH1 = N3.frac (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453) (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919) := rfl
  have hInt19 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2098603719307034865025 : Int) * (135904816198180632959348161559503830145646858675969804437664452224805207126896136427202086816453 : Int) * (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) = (285210352745240834259917851955830106834802961272796856869476962229567982842153164559981395452689114652794978804256325 : Int) * 354699257757053866978689 * 406266103797146849798361645054445028103638235388848223479994830944535902414915227471146643799919 := rfl
  have hBridge23 : ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH1) = N3.frac (285210352745240834259917851955830106834802961272796856869476962229567982842153164559981395452689114652794978804256325) (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 + (285210352745240834259917851955830106834802961272796856869476962229567982842153164559981395452689114652794978804256325 : Int) * 1) * (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) = (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516 : Int) * 1 * 144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH1)) = N3.frac (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516) (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516 : Int) * 144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 = (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516 : Int) * 144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P05LogY ^ 2) * q11EdgeS002G008082P05LogH1)) = q11EdgeS002G008082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 0 5 q11EdgeS002G008082P05LogH1 q11EdgeS002G008082P05LogH0 q11EdgeS002G008082P05LogH1_exact hBridge32
theorem q11EdgeS002G008082P05LogP0_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P05LogP0 := by
  have hBridge1 : q11EdgeS002G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P05LogP1_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P05LogP1 := by
  have hBridge1 : q11EdgeS002G008082P05LogP1 = N3.frac (2098603719307034865025) (354699257757053866978689) := rfl
  have hBridge2 : q11EdgeS002G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt4 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge8 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge10 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2098603719307034865025 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 1 * 354699257757053866978689 := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogP0 * (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2098603719307034865025 : Int) * 354699257757053866978689 = (2098603719307034865025 : Int) * 354699257757053866978689 := rfl
  have hBridge19 : (q11EdgeS002G008082P05LogP0 * (q11EdgeS002G008082P05LogY ^ 2)) = q11EdgeS002G008082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 0 q11EdgeS002G008082P05LogP0 q11EdgeS002G008082P05LogP1 q11EdgeS002G008082P05LogP0_exact hBridge19
theorem q11EdgeS002G008082P05LogP2_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P05LogP2 := by
  have hBridge1 : q11EdgeS002G008082P05LogP2 = N3.frac (4404137570689319980302526464290919968250625) (125811563453404937825766203775532539081180158721) := rfl
  have hBridge2 : q11EdgeS002G008082P05LogP1 = N3.frac (2098603719307034865025) (354699257757053866978689) := rfl
  have hBridge3 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt4 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge8 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge10 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge9.trans hBridge8
  have hInt11 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125811563453404937825766203775532539081180158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2098603719307034865025 : Int) * (2098603719307034865025 : Int) * (125811563453404937825766203775532539081180158721 : Int) = (4404137570689319980302526464290919968250625 : Int) * 354699257757053866978689 * 354699257757053866978689 := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogP1 * (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (4404137570689319980302526464290919968250625) (125811563453404937825766203775532539081180158721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125811563453404937825766203775532539081180158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125811563453404937825766203775532539081180158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4404137570689319980302526464290919968250625 : Int) * 125811563453404937825766203775532539081180158721 = (4404137570689319980302526464290919968250625 : Int) * 125811563453404937825766203775532539081180158721 := rfl
  have hBridge19 : (q11EdgeS002G008082P05LogP1 * (q11EdgeS002G008082P05LogY ^ 2)) = q11EdgeS002G008082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 1 q11EdgeS002G008082P05LogP1 q11EdgeS002G008082P05LogP2 q11EdgeS002G008082P05LogP1_exact hBridge19
theorem q11EdgeS002G008082P05LogP3_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P05LogP3 := by
  have hBridge1 : q11EdgeS002G008082P05LogP3 = N3.frac (9242539486188456088812015539418067214932176643859282932246890625) (44625268174177216189965380204027350567590070108556462440047793744496769) := rfl
  have hBridge2 : q11EdgeS002G008082P05LogP2 = N3.frac (4404137570689319980302526464290919968250625) (125811563453404937825766203775532539081180158721) := rfl
  have hBridge3 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt4 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge8 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge10 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge9.trans hBridge8
  have hInt11 : (125811563453404937825766203775532539081180158721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44625268174177216189965380204027350567590070108556462440047793744496769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4404137570689319980302526464290919968250625 : Int) * (2098603719307034865025 : Int) * (44625268174177216189965380204027350567590070108556462440047793744496769 : Int) = (9242539486188456088812015539418067214932176643859282932246890625 : Int) * 125811563453404937825766203775532539081180158721 * 354699257757053866978689 := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogP2 * (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (9242539486188456088812015539418067214932176643859282932246890625) (44625268174177216189965380204027350567590070108556462440047793744496769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44625268174177216189965380204027350567590070108556462440047793744496769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44625268174177216189965380204027350567590070108556462440047793744496769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9242539486188456088812015539418067214932176643859282932246890625 : Int) * 44625268174177216189965380204027350567590070108556462440047793744496769 = (9242539486188456088812015539418067214932176643859282932246890625 : Int) * 44625268174177216189965380204027350567590070108556462440047793744496769 := rfl
  have hBridge19 : (q11EdgeS002G008082P05LogP2 * (q11EdgeS002G008082P05LogY ^ 2)) = q11EdgeS002G008082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 2 q11EdgeS002G008082P05LogP2 q11EdgeS002G008082P05LogP3 q11EdgeS002G008082P05LogP2_exact hBridge19
theorem q11EdgeS002G008082P05LogP4_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P05LogP4 := by
  have hBridge1 : q11EdgeS002G008082P05LogP4 = N3.frac (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625) (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841) := rfl
  have hBridge2 : q11EdgeS002G008082P05LogP3 = N3.frac (9242539486188456088812015539418067214932176643859282932246890625) (44625268174177216189965380204027350567590070108556462440047793744496769) := rfl
  have hBridge3 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt4 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge8 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge10 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge9.trans hBridge8
  have hInt11 : (44625268174177216189965380204027350567590070108556462440047793744496769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9242539486188456088812015539418067214932176643859282932246890625 : Int) * (2098603719307034865025 : Int) * (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 : Int) = (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625 : Int) * 44625268174177216189965380204027350567590070108556462440047793744496769 * 354699257757053866978689 := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogP3 * (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625) (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625 : Int) * 15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 = (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625 : Int) * 15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 := rfl
  have hBridge19 : (q11EdgeS002G008082P05LogP3 * (q11EdgeS002G008082P05LogY ^ 2)) = q11EdgeS002G008082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 3 q11EdgeS002G008082P05LogP3 q11EdgeS002G008082P05LogP4 q11EdgeS002G008082P05LogP3_exact hBridge19
theorem q11EdgeS002G008082P05LogP5_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P05LogP5 := by
  have hBridge1 : q11EdgeS002G008082P05LogP5 = N3.frac (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625) (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449) := rfl
  have hBridge2 : q11EdgeS002G008082P05LogP4 = N3.frac (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625) (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841) := rfl
  have hBridge3 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt4 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge8 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge10 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge9.trans hBridge8
  have hInt11 : (15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19396427741557224946479195569850083556792067071951108194663342122006944658022812890625 : Int) * (2098603719307034865025 : Int) * (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 : Int) = (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625 : Int) * 15828549498590137005130973183939416679362528651513567148571227179657242951230463407966752355841 * 354699257757053866978689 := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogP4 * (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625) (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625 : Int) * 5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 = (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625 : Int) * 5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 := rfl
  have hBridge19 : (q11EdgeS002G008082P05LogP4 * (q11EdgeS002G008082P05LogY ^ 2)) = q11EdgeS002G008082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 4 q11EdgeS002G008082P05LogP4 q11EdgeS002G008082P05LogP5 q11EdgeS002G008082P05LogP4_exact hBridge19
theorem q11EdgeS002G008082P05LogP6_exact : (q11EdgeS002G008082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P05LogP6 := by
  have hBridge1 : q11EdgeS002G008082P05LogP6 = N3.frac (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625) (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361) := rfl
  have hBridge2 : q11EdgeS002G008082P05LogP5 = N3.frac (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625) (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449) := rfl
  have hBridge3 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hInt4 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge8 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge10 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge9.trans hBridge8
  have hInt11 : (5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40705415399702142697597003923771512285504078031238660478919121198160756476899657654295444373618876962890625 : Int) * (2098603719307034865025 : Int) * (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 : Int) = (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625 : Int) * 5614374758520708749819413425459983109841587667645842694690569456900235021261750694933334167989358382870609627691672449 * 354699257757053866978689 := rfl
  have hBridge15 : (q11EdgeS002G008082P05LogP5 * (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625) (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625 : Int) * 1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 = (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625 : Int) * 1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 := rfl
  have hBridge19 : (q11EdgeS002G008082P05LogP5 * (q11EdgeS002G008082P05LogY ^ 2)) = q11EdgeS002G008082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05LogY ^ 2) 5 q11EdgeS002G008082P05LogP5 q11EdgeS002G008082P05LogP6 q11EdgeS002G008082P05LogP5_exact hBridge19
def q11EdgeS002G008082P05LogPositive : QI := ⟨((116450674887 : Rat) / 137438953472), ((465802699549 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082P05LogPositive_exact : logPos q11EdgeS002G008082P05LogArgument q11EdgeS002G008082P05LogK = q11EdgeS002G008082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P05LogArgument q11EdgeS002G008082P05LogK q11EdgeS002G008082P05LogDown q11EdgeS002G008082P05LogUp q11EdgeS002G008082P05LogY q11EdgeS002G008082P05LogH0 q11EdgeS002G008082P05LogP6 q11EdgeS002G008082P05LogPositive
    q11EdgeS002G008082P05LogDown_exact q11EdgeS002G008082P05LogUp_exact q11EdgeS002G008082P05LogY_exact q11EdgeS002G008082P05LogH0_exact q11EdgeS002G008082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05LogDown = N3.frac (320688426689) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G008082P05LogUp = N3.frac (1282753706757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P05LogY = N3.frac (45810519745) (595566333633) := rfl
  have hBridge7 : q11EdgeS002G008082P05LogH0 = N3.frac (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516) (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191) := rfl
  have hBridge8 : q11EdgeS002G008082P05LogP6 = N3.frac (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625) (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320688426689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320688426688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595566333633 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595566333632 rfl
  have hInt15 : (0 : Int) * 595566333633 ≤ (45810519745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45810519745 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G008082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45810519745 : Int) * (144387495821443432079624862438762063259435553097516092687260759689335600195227087667848891707179554274998442089557182516 : Int) * (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) = (6614466228259339339684221172943818352303311462728756874505009141712008578674876354366837655228115729375115291187898367955786778420 : Int) * 595566333633 * 144102285468698191245364944586806233152600750136243295830391282727106032212384934503288910311726865160345647110752926191 := rfl
  have hBridge21 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0) = N3.frac (6614466228259339339684221172943818352303311462728756874505009141712008578674876354366837655228115729375115291187898367955786778420) (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6614466228259339339684221172943818352303311462728756874505009141712008578674876354366837655228115729375115291187898367955786778420 : Int) * (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) = (13228932456518678679368442345887636704606622925457513749010018283424017157349752708733675310456231458750230582375796735911573556840 : Int) * 1 * 85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) = N3.frac (13228932456518678679368442345887636704606622925457513749010018283424017157349752708733675310456231458750230582375796735911573556840) (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1186019468014611314080006103722619901568709395106137638356647421158148874577928377803102083045459813293511435290360380588553468022862475461527844194328513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45810519745 : Int) * (85424536153752769880479868606044473680192629609543524920046418700378633737243863286268016805589510557652158174327579980712890625 : Int) * (1186019468014611314080006103722619901568709395106137638356647421158148874577928377803102083045459813293511435290360380588553468022862475461527844194328513 : Int) = (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * 595566333633 * 1991414559617233934279990644339168553542155480964625344102584754973402307278784204371121968169647372330773856226323205541725742437073051439361 := rfl
  have hBridge31 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) = N3.frac (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625) (1186019468014611314080006103722619901568709395106137638356647421158148874577928377803102083045459813293511435290360380588553468022862475461527844194328513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595566333633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45810519745 : Int) * (45810519745 : Int) * (354699257757053866978689 : Int) = (2098603719307034865025 : Int) * 595566333633 * 595566333633 := rfl
  have hBridge36 : (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) = N3.frac (2098603719307034865025) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G008082P05LogY ^ 2) = (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogY) := pow_two q11EdgeS002G008082P05LogY
  have hBridge38 : (q11EdgeS002G008082P05LogY ^ 2) = N3.frac (2098603719307034865025) (354699257757053866978689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 354699257757053866978689 - (2098603719307034865025 : Int) * 1) * (354699257757053866978689 : Int) = (352600654037746832113664 : Int) * 1 * 354699257757053866978689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2)) = N3.frac (352600654037746832113664) (354699257757053866978689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1186019468014611314080006103722619901568709395106137638356647421158148874577928377803102083045459813293511435290360380588553468022862475461527844194328513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (354699257757053866978689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1179002298363664910327454138004293278542196569813503915492927839126483525737447240733946265036749474981820677598068683105671287630443304688557504319193088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352600654037746832113664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * 354699257757053866978689 * (1179002298363664910327454138004293278542196569813503915492927839126483525737447240733946265036749474981820677598068683105671287630443304688557504319193088 : Int) = (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * 1186019468014611314080006103722619901568709395106137638356647421158148874577928377803102083045459813293511435290360380588553468022862475461527844194328513 * (352600654037746832113664 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))) = N3.frac (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625) (1179002298363664910327454138004293278542196569813503915492927839126483525737447240733946265036749474981820677598068683105671287630443304688557504319193088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1179002298363664910327454138004293278542196569813503915492927839126483525737447240733946265036749474981820677598068683105671287630443304688557504319193088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * (589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 : Int) = (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * 1 * 1179002298363664910327454138004293278542196569813503915492927839126483525737447240733946265036749474981820677598068683105671287630443304688557504319193088 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2)))) = N3.frac (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625) (589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G008082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G008082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G008082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G008082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1282753706757 : Int) * 274877906944 - (320688426689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G008082P05LogUp - q11EdgeS002G008082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1282753706756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320688426689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1282753706756 : Int) = (1 : Int) * 1099511627776 * (320688426689 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G008082P05LogUp - q11EdgeS002G008082P05LogDown) / q11EdgeS002G008082P05LogDown) = N3.frac (1) (1282753706756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13228932456518678679368442345887636704606622925457513749010018283424017157349752708733675310456231458750230582375796735911573556840 : Int) * 589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 - (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * 85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903) * (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) = (6996795354584193109695756709009899419301576181063690791752779050334823392503545137699443087550602690012838460408463670520838246173862953560675792199414515 : Int) * 85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 * 589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) = N3.frac (6996795354584193109695756709009899419301576181063690791752779050334823392503545137699443087550602690012838460408463670520838246173862953560675792199414515) (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G008082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6996795354584193109695756709009899419301576181063690791752779050334823392503545137699443087550602690012838460408463670520838246173862953560675792199414515 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888) * (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 : Int) = (18339084117644442859520048581417090773417752190541901542469720264983714003921095530877502266017323830758958803426409037353796728132415895012852591183754510796947246689423 : Int) * 45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogK : Rat) * L2.lo)) = N3.frac (18339084117644442859520048581417090773417752190541901542469720264983714003921095530877502266017323830758958803426409037353796728132415895012852591183754510796947246689423) (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13228932456518678679368442345887636704606622925457513749010018283424017157349752708733675310456231458750230582375796735911573556840 : Int) * 589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 + (3913342400178957620458164310852205987874597274131465288786686010190232639796133140955661571234450099766210152886896754804514595152587890625 : Int) * 85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903) * (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) = (6996795354584795764425384268483449976605447420785823479732995295989296542149114433525971692054309861894808565723827666884382828274102848808329290734570765 : Int) * 85822469824728514745420658352628398383685803757287944929782332469586461273168091017008616294502936208455619708761959741700129881903 * 589501149181832455163727069002146639271098284906751957746463919563241762868723620366973132518374737490910338799034341552835643815221652344278752159596544 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) = N3.frac (6996795354584795764425384268483449976605447420785823479732995295989296542149114433525971692054309861894808565723827666884382828274102848808329290734570765) (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1282753706756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6996795354584795764425384268483449976605447420785823479732995295989296542149114433525971692054309861894808565723827666884382828274102848808329290734570765 : Int) * 1282753706756 + (1 : Int) * 45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888) * (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) = (6996795354620181815736663227482832583970630928628907299292389757921629099047239819043983929484274987021378436020591614914771211801092032675374960550022413 : Int) * 45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 * 1282753706756 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogUp - q11EdgeS002G008082P05LogDown) / q11EdgeS002G008082P05LogDown)) = N3.frac (6996795354620181815736663227482832583970630928628907299292389757921629099047239819043983929484274987021378436020591614914771211801092032675374960550022413) (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G008082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6996795354620181815736663227482832583970630928628907299292389757921629099047239819043983929484274987021378436020591614914771211801092032675374960550022413 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888) * (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 : Int) = (18339084117661603611857646479404425150571464335335594035318824800813556384106304997406828923157370911646179618520423586218510903220704547153597521891867210892366874792817 : Int) * 45391588487001099047606984313165291223874567937819900746477721806369615740891718768256931203914854786800096087525644299568344573772067230509463916288933888 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogUp - q11EdgeS002G008082P05LogDown) / q11EdgeS002G008082P05LogDown)) + ((q11EdgeS002G008082P05LogK : Rat) * L2.hi)) = N3.frac (18339084117661603611857646479404425150571464335335594035318824800813556384106304997406828923157370911646179618520423586218510903220704547153597521891867210892366874792817) (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931605399096 : Int) * 21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 ≤ (18339084117644442859520048581417090773417752190541901542469720264983714003921095530877502266017323830758958803426409037353796728132415895012852591183754510796947246689423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8709807418640574200927495940211136633196477284522385457871862113056368163720467161723072003866215929019730583261254479828146180838148737976810511710034219088909852213248 rfl
  have hInt114 : (18339084117644442859520048581417090773417752190541901542469720264983714003921095530877502266017323830758958803426409037353796728132415895012852591183754510796947246689423 : Int) * 1099511627776 < ((931605399096 : Int)+1) * 21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12934588641826716223232023404674351506849913219275098342290320602535832945637232598836454060012251052295928027810162517875570370833865131551704310433965780911090147786751 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogK : Rat) * L2.lo))) = N3.frac (931605399096) 1099511627776 := root129_rdn_cert (931605399096 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931605399098 : Int)-1) * 21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 < (18339084117661603611857646479404425150571464335335594035318824800813556384106304997406828923157370911646179618520423586218510903220704547153597521891867210892366874792817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5933858094746345678577991850806794576203123290835069791964589792414075957547309434445364643573045628473519069058012942429754058585620684545618900339380036832202422484991 rfl
  have hInt118 : (18339084117661603611857646479404425150571464335335594035318824800813556384106304997406828923157370911646179618520423586218510903220704547153597521891867210892366874792817 : Int) * 1099511627776 ≤ (931605399098 : Int) * 21644396060467290424159519344885488140046390503797483800162182715592201109357699760559526063878466981315658611071416997703716551672013869528514822144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15710537965720944745581527494078693563843267212962414008197592923178125151810390326114161420305421352842139542013404055273962493086393184982895921804619963167797577515008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogUp - q11EdgeS002G008082P05LogDown) / q11EdgeS002G008082P05LogDown)) + ((q11EdgeS002G008082P05LogK : Rat) * L2.hi))) = N3.frac (931605399098) 1099511627776 := root129_rup_cert (931605399098 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G008082P05LogPositive.lo = N3.frac (116450674887) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G008082P05LogPositive.hi = N3.frac (465802699549) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931605399096 : Int) * 137438953472 = (116450674887 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogK : Rat) * L2.lo))) = q11EdgeS002G008082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931605399098 : Int) * 549755813888 = (465802699549 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P05LogY * q11EdgeS002G008082P05LogP6) / ((1 : Rat) - (q11EdgeS002G008082P05LogY ^ 2))))) + ((q11EdgeS002G008082P05LogUp - q11EdgeS002G008082P05LogDown) / q11EdgeS002G008082P05LogDown)) + ((q11EdgeS002G008082P05LogK : Rat) * L2.hi))) = q11EdgeS002G008082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G008082P05LogValue : QI := ⟨((116450674887 : Rat) / 137438953472), ((465802699549 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082P05LogValue_exact : logI q11EdgeS002G008082P05LogArgument = q11EdgeS002G008082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P05LogArgument q11EdgeS002G008082P05LogK q11EdgeS002G008082P05LogPositive q11EdgeS002G008082P05LogValue q11EdgeS002G008082P05LogK_exact q11EdgeS002G008082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05LogArgument = N3.frac (14718331323571544658439345549799909016963769) (6307904762420095106171476024053307506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6307904762420095106171476024053307506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6307904762420095106171476024053307506249999 rfl
  have hInt7 : (0 : Int) * 6307904762420095106171476024053307506250000 < (14718331323571544658439345549799909016963769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14718331323571544658439345549799909016963768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P05LogPositive.lo = N3.frac (116450674887) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G008082P05LogPositive.hi = N3.frac (465802699549) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G008082P05LogValue.lo = N3.frac (116450674887) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G008082P05LogValue.hi = N3.frac (465802699549) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116450674887 : Int) * 137438953472 = (116450674887 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G008082P05LogPositive.lo = q11EdgeS002G008082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465802699549 : Int) * 549755813888 = (465802699549 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G008082P05LogPositive.hi = q11EdgeS002G008082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P05AtanMagnitude : Rat := ((123117889693759710923 : Rat) / 12554942175000000000)
def q11EdgeS002G008082P05AtanReduced : Rat := ((12554942175000000000 : Rat) / 123117889693759710923)
def q11EdgeS002G008082P05AtanRatio : Rat := ((12554942175000000000 : Rat) / 123117889693759710923)
def q11EdgeS002G008082P05AtanDown : Rat := ((112122656925 : Rat) / 1099511627776)
def q11EdgeS002G008082P05AtanUp : Rat := ((56061328463 : Rat) / 549755813888)
def q11EdgeS002G008082P05AtanIndex : Nat := 0
theorem q11EdgeS002G008082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P05AtanArgument = q11EdgeS002G008082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P05AtanArgument = N3.frac (123117889693759710923) (12554942175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12554942175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12554942174999999999 rfl
  have hInt5 : (0 : Int) * 12554942175000000000 ≤ (123117889693759710923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123117889693759710923 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P05AtanMagnitude = N3.frac (123117889693759710923) (12554942175000000000) := rfl
  have hInt8 : (12554942175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12554942175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123117889693759710923 : Int) * 12554942175000000000 = (123117889693759710923 : Int) * 12554942175000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P05AtanArgument = q11EdgeS002G008082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P05AtanMagnitude = q11EdgeS002G008082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P05AtanMagnitude = N3.frac (123117889693759710923) (12554942175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12554942175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12554942174999999999 rfl
  have hInt5 : (1 : Int) * 12554942175000000000 < (123117889693759710923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110562947518759710922 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12554942175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12554942175000000000 * (123117889693759710923 : Int) = (12554942175000000000 : Int) * 1 * (123117889693759710923 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P05AtanMagnitude) = N3.frac (12554942175000000000) (123117889693759710923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P05AtanReduced = N3.frac (12554942175000000000) (123117889693759710923) := rfl
  have hInt14 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12554942175000000000 : Int) * 123117889693759710923 = (12554942175000000000 : Int) * 123117889693759710923 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P05AtanMagnitude) = q11EdgeS002G008082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P05AtanIndex_exact : atIdx q11EdgeS002G008082P05AtanReduced = q11EdgeS002G008082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P05AtanReduced = N3.frac (12554942175000000000) (123117889693759710923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (123117889693759710923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123117889693759710922 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12554942175000000000 : Int) * 8 < (1 : Int) * 123117889693759710923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22678352293759710922 rfl
  have hBridge13 : q11EdgeS002G008082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P05AtanIndex]
theorem q11EdgeS002G008082P05AtanRatio_exact : (q11EdgeS002G008082P05AtanReduced - (q11EdgeS002G008082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P05AtanReduced * ((q11EdgeS002G008082P05AtanIndex : Rat) / 4)) = q11EdgeS002G008082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P05AtanReduced = N3.frac (12554942175000000000) (123117889693759710923) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12554942175000000000 : Int) * 1 - (0 : Int) * 123117889693759710923) * (123117889693759710923 : Int) = (12554942175000000000 : Int) * 123117889693759710923 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P05AtanReduced - ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (12554942175000000000) (123117889693759710923) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12554942175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 123117889693759710923 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P05AtanReduced * ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P05AtanReduced * ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12554942175000000000 : Int) * 1 * (123117889693759710923 : Int) = (12554942175000000000 : Int) * 123117889693759710923 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P05AtanReduced - ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P05AtanReduced * ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12554942175000000000) (123117889693759710923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P05AtanRatio = N3.frac (12554942175000000000) (123117889693759710923) := rfl
  have hInt35 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (123117889693759710923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12554942175000000000 : Int) * 123117889693759710923 = (12554942175000000000 : Int) * 123117889693759710923 := rfl
  have hBridge38 : ((q11EdgeS002G008082P05AtanReduced - ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P05AtanReduced * ((q11EdgeS002G008082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P05AtanDown_exact : rdn q11EdgeS002G008082P05AtanRatio = q11EdgeS002G008082P05AtanDown := by
  have hBridge1 : q11EdgeS002G008082P05AtanRatio = N3.frac (12554942175000000000) (123117889693759710923) := rfl
  have hInt2 : 0 < (123117889693759710923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112122656925 : Int) * 123117889693759710923 ≤ (12554942175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4390471593295908225 rfl
  have hInt4 : (12554942175000000000 : Int) * 1099511627776 < ((112122656925 : Int)+1) * 123117889693759710923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118727418100463802697 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P05AtanRatio) = N3.frac (112122656925) 1099511627776 := root129_rdn_cert (112122656925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112122656925 : Int) * 1099511627776 = (112122656925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P05AtanRatio) = q11EdgeS002G008082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P05AtanUp_exact : rup q11EdgeS002G008082P05AtanRatio = q11EdgeS002G008082P05AtanUp := by
  have hBridge1 : q11EdgeS002G008082P05AtanRatio = N3.frac (12554942175000000000) (123117889693759710923) := rfl
  have hInt2 : 0 < (123117889693759710923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112122656926 : Int)-1) * 123117889693759710923 < (12554942175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4390471593295908224 rfl
  have hInt4 : (12554942175000000000 : Int) * 1099511627776 ≤ (112122656926 : Int) * 123117889693759710923 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118727418100463802698 rfl
  have hBridge5 : (rup q11EdgeS002G008082P05AtanRatio) = N3.frac (112122656926) 1099511627776 := root129_rup_cert (112122656926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P05AtanUp = N3.frac (56061328463) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112122656926 : Int) * 549755813888 = (56061328463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P05AtanRatio) = q11EdgeS002G008082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P05AtanH0 : Rat := ((198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G008082P05AtanH1 : Rat := ((163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G008082P05AtanH2 : Rat := ((135044798692418260864598913400880806721845596659246886829737694391863225877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G008082P05AtanH3 : Rat := ((15947596981661947808369498320767566637534404637111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G008082P05AtanH4 : Rat := ((13185040603997629667667311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P05AtanP1 : Rat := ((12571490195921250455625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082P05AtanP2 : Rat := ((158042365746144120165906642595739270094140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082P05AtanP3 : Rat := ((1986828051517851267174285294467461827847484429396603862424072265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082P05AtanP4 : Rat := ((24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082P05AtanP5 : Rat := ((314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082P05AtanP6 : Rat := ((3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082P05AtanH6_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 6 0 = q11EdgeS002G008082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P05AtanH5_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 5 1 = q11EdgeS002G008082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12571490195921250455625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH6)) = q11EdgeS002G008082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P05AtanDown ^ 2) 5 0 q11EdgeS002G008082P05AtanH6 q11EdgeS002G008082P05AtanH5 q11EdgeS002G008082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22bcc8bf2a3e717f : q11EdgeS002G008082P05AtanH4 = N3.frac (13185040603997629667667311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanH4_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 4 2 = q11EdgeS002G008082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH4 = N3.frac (13185040603997629667667311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22bcc8bf2a3e717f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12571490195921250455625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12571490195921250455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH5) = N3.frac (-12571490195921250455625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12571490195921250455625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185040603997629667667311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH5)) = N3.frac (13185040603997629667667311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185040603997629667667311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185040603997629667667311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH5)) = q11EdgeS002G008082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P05AtanDown ^ 2) 4 1 q11EdgeS002G008082P05AtanH5 q11EdgeS002G008082P05AtanH4 q11EdgeS002G008082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3186832804e39732 : q11EdgeS002G008082P05AtanH3 = N3.frac (15947596981661947808369498320767566637534404637111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanH3_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 3 3 = q11EdgeS002G008082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH3 = N3.frac (15947596981661947808369498320767566637534404637111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3186832804e39732
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P05AtanH4 = N3.frac (13185040603997629667667311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22bcc8bf2a3e717f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12571490195921250455625 : Int) * (13185040603997629667667311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18417289853997755981576405587363796954407619375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH4) = N3.frac (-18417289853997755981576405587363796954407619375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18417289853997755981576405587363796954407619375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15947596981661947808369498320767566637534404637111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH4)) = N3.frac (15947596981661947808369498320767566637534404637111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15947596981661947808369498320767566637534404637111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15947596981661947808369498320767566637534404637111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH4)) = q11EdgeS002G008082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P05AtanDown ^ 2) 3 2 q11EdgeS002G008082P05AtanH4 q11EdgeS002G008082P05AtanH3 q11EdgeS002G008082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4fb0063516356336 : q11EdgeS002G008082P05AtanH2 = N3.frac (135044798692418260864598913400880806721845596659246886829737694391863225877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanH2_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 2 4 = q11EdgeS002G008082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH2 = N3.frac (135044798692418260864598913400880806721845596659246886829737694391863225877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fb0063516356336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P05AtanH3 = N3.frac (15947596981661947808369498320767566637534404637111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3186832804e39732
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12571490195921250455625 : Int) * (15947596981661947808369498320767566637534404637111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-200485059103466502662998831264783799374132680035154589125196621533699375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH3) = N3.frac (-200485059103466502662998831264783799374132680035154589125196621533699375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-200485059103466502662998831264783799374132680035154589125196621533699375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135044798692418260864598913400880806721845596659246886829737694391863225877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH3)) = N3.frac (135044798692418260864598913400880806721845596659246886829737694391863225877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135044798692418260864598913400880806721845596659246886829737694391863225877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135044798692418260864598913400880806721845596659246886829737694391863225877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH3)) = q11EdgeS002G008082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P05AtanDown ^ 2) 2 3 q11EdgeS002G008082P05AtanH3 q11EdgeS002G008082P05AtanH2 q11EdgeS002G008082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b72b676c06620638 : q11EdgeS002G008082P05AtanH1 = N3.frac (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanH1_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 1 5 = q11EdgeS002G008082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH1 = N3.frac (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b72b676c06620638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P05AtanH2 = N3.frac (135044798692418260864598913400880806721845596659246886829737694391863225877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fb0063516356336
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12571490195921250455625 : Int) * (135044798692418260864598913400880806721845596659246886829737694391863225877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-339542872554379013924686837896281804294162674434892962485510646366094738930303356029373708041625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH2) = N3.frac (-339542872554379013924686837896281804294162674434892962485510646366094738930303356029373708041625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-339542872554379013924686837896281804294162674434892962485510646366094738930303356029373708041625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH2)) = N3.frac (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH2)) = q11EdgeS002G008082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P05AtanDown ^ 2) 1 4 q11EdgeS002G008082P05AtanH2 q11EdgeS002G008082P05AtanH1 q11EdgeS002G008082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33ab84ba6a6df8ff : q11EdgeS002G008082P05AtanH0 = N3.frac (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanH0_exact : hsum (-q11EdgeS002G008082P05AtanDown ^ 2) 0 6 = q11EdgeS002G008082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge8 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (-12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P05AtanH0 = N3.frac (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33ab84ba6a6df8ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P05AtanH1 = N3.frac (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b72b676c06620638
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12571490195921250455625 : Int) * (163452373148246939302642610861366667411525760198157584398465671863212634668318412283679959569991477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-684946635511082750705913909511814262895465246794705091763057777261700303229262793175565059440353676281534747421205569375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH1) = N3.frac (-684946635511082750705913909511814262895465246794705091763057777261700303229262793175565059440353676281534747421205569375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-684946635511082750705913909511814262895465246794705091763057777261700303229262793175565059440353676281534747421205569375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH1)) = N3.frac (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P05AtanDown ^ 2)) * q11EdgeS002G008082P05AtanH1)) = q11EdgeS002G008082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P05AtanDown ^ 2) 0 5 q11EdgeS002G008082P05AtanH1 q11EdgeS002G008082P05AtanH0 q11EdgeS002G008082P05AtanH1_exact hBridge33
theorem q11EdgeS002G008082P05AtanP0_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_056ee31deeec4ed9 : q11EdgeS002G008082P05AtanP1 = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanP1_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP1 = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_056ee31deeec4ed9
  have hBridge2 : q11EdgeS002G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge10 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12571490195921250455625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05AtanP0 * (q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12571490195921250455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12571490195921250455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P05AtanP0 * (q11EdgeS002G008082P05AtanDown ^ 2)) = q11EdgeS002G008082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05AtanDown ^ 2) 0 q11EdgeS002G008082P05AtanP0 q11EdgeS002G008082P05AtanP1 q11EdgeS002G008082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_47855302f48e68d5 : q11EdgeS002G008082P05AtanP2 = N3.frac (158042365746144120165906642595739270094140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanP2_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP2 = N3.frac (158042365746144120165906642595739270094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47855302f48e68d5
  have hBridge2 : q11EdgeS002G008082P05AtanP1 = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_056ee31deeec4ed9
  have hBridge3 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge10 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12571490195921250455625 : Int) * (12571490195921250455625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (158042365746144120165906642595739270094140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05AtanP1 * (q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (158042365746144120165906642595739270094140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158042365746144120165906642595739270094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (158042365746144120165906642595739270094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P05AtanP1 * (q11EdgeS002G008082P05AtanDown ^ 2)) = q11EdgeS002G008082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05AtanDown ^ 2) 1 q11EdgeS002G008082P05AtanP1 q11EdgeS002G008082P05AtanP2 q11EdgeS002G008082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47e55858af19ac89 : q11EdgeS002G008082P05AtanP3 = N3.frac (1986828051517851267174285294467461827847484429396603862424072265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanP3_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP3 = N3.frac (1986828051517851267174285294467461827847484429396603862424072265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47e55858af19ac89
  have hBridge2 : q11EdgeS002G008082P05AtanP2 = N3.frac (158042365746144120165906642595739270094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47855302f48e68d5
  have hBridge3 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge10 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158042365746144120165906642595739270094140625 : Int) * (12571490195921250455625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1986828051517851267174285294467461827847484429396603862424072265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05AtanP2 * (q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (1986828051517851267174285294467461827847484429396603862424072265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1986828051517851267174285294467461827847484429396603862424072265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1986828051517851267174285294467461827847484429396603862424072265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P05AtanP2 * (q11EdgeS002G008082P05AtanDown ^ 2)) = q11EdgeS002G008082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05AtanDown ^ 2) 2 q11EdgeS002G008082P05AtanP2 q11EdgeS002G008082P05AtanP3 q11EdgeS002G008082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e851fb41061f2eeb : q11EdgeS002G008082P05AtanP4 = N3.frac (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanP4_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP4 = N3.frac (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e851fb41061f2eeb
  have hBridge2 : q11EdgeS002G008082P05AtanP3 = N3.frac (1986828051517851267174285294467461827847484429396603862424072265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47e55858af19ac89
  have hBridge3 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge10 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1986828051517851267174285294467461827847484429396603862424072265625 : Int) * (12571490195921250455625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05AtanP3 * (q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P05AtanP3 * (q11EdgeS002G008082P05AtanDown ^ 2)) = q11EdgeS002G008082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05AtanDown ^ 2) 3 q11EdgeS002G008082P05AtanP3 q11EdgeS002G008082P05AtanP4 q11EdgeS002G008082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1df59a6e8a72a3a3 : q11EdgeS002G008082P05AtanP5 = N3.frac (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanP5_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP5 = N3.frac (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1df59a6e8a72a3a3
  have hBridge2 : q11EdgeS002G008082P05AtanP4 = N3.frac (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e851fb41061f2eeb
  have hBridge3 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge10 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24977389370637988320459204388235678049133314960216365566355067871361934438549957275390625 : Int) * (12571490195921250455625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05AtanP4 * (q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P05AtanP4 * (q11EdgeS002G008082P05AtanDown ^ 2)) = q11EdgeS002G008082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05AtanDown ^ 2) 4 q11EdgeS002G008082P05AtanP4 q11EdgeS002G008082P05AtanP5 q11EdgeS002G008082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4027482b3049298 : q11EdgeS002G008082P05AtanP6 = N3.frac (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanP6_exact : (q11EdgeS002G008082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P05AtanP6 = N3.frac (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4027482b3049298
  have hBridge2 : q11EdgeS002G008082P05AtanP5 = N3.frac (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1df59a6e8a72a3a3
  have hBridge3 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112122656925 : Int) * (112122656925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12571490195921250455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P05AtanDown ^ 2) = (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanDown) := pow_two q11EdgeS002G008082P05AtanDown
  have hBridge10 : (q11EdgeS002G008082P05AtanDown ^ 2) = N3.frac (12571490195921250455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314003005592683122403200684601362270495743315062851732339434313159972247537483598896037683686699771881103515625 : Int) * (12571490195921250455625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P05AtanP5 * (q11EdgeS002G008082P05AtanDown ^ 2)) = N3.frac (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P05AtanP5 * (q11EdgeS002G008082P05AtanDown ^ 2)) = q11EdgeS002G008082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P05AtanDown ^ 2) 5 q11EdgeS002G008082P05AtanP5 q11EdgeS002G008082P05AtanP6 q11EdgeS002G008082P05AtanP5_exact hBridge19
def q11EdgeS002G008082P05AtanSeries : QI := ⟨((349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Rat) / (1001 * 2 ^ 520)), ((349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G008082P05AtanShifted : QI := ⟨((349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Rat) / (1001 * 2 ^ 520)), ((349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G008082P05AtanPositive : QI := ⟨((481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G008082P05AtanValue : QI := ⟨((1615372412701 : Rat) / 1099511627776), ((1615372412703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_917a97031b984ef3 : q11EdgeS002G008082P05AtanSeries.lo = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfeeae4544bda568 : q11EdgeS002G008082P05AtanSeries.hi = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanSeries_exact : atser q11EdgeS002G008082P05AtanRatio = q11EdgeS002G008082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P05AtanRatio q11EdgeS002G008082P05AtanDown q11EdgeS002G008082P05AtanUp q11EdgeS002G008082P05AtanH0 q11EdgeS002G008082P05AtanP6 q11EdgeS002G008082P05AtanSeries
    q11EdgeS002G008082P05AtanDown_exact q11EdgeS002G008082P05AtanUp_exact q11EdgeS002G008082P05AtanH0_exact q11EdgeS002G008082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05AtanDown = N3.frac (112122656925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P05AtanUp = N3.frac (56061328463) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P05AtanH0 = N3.frac (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33ab84ba6a6df8ff
  have hBridge7 : q11EdgeS002G008082P05AtanP6 = N3.frac (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4027482b3049298
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (112122656925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112122656925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (112122656925 : Int) * (198148293977180878652799862334720100060491880801055505396197712676368166592067509193307127143130259344283009494480351420577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (22216913185877495435857935155243051294984202897804740609420362337882151497793631759720458522826549439045319333656138123482791356545725 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanH0) = N3.frac (22216913185877495435857935155243051294984202897804740609420362337882151497793631759720458522826549439045319333656138123482791356545725) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (112122656925 : Int) * (3947485706298221449003700992763509542827491787739324385468662963666674984542971325051112614566797097215571347057766973972320556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) = N3.frac (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) / (13 : Rat)) = N3.frac (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((22216913185877495435857935155243051294984202897804740609420362337882151497793631759720458522826549439045319333656138123482791356545725 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanH0) - ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) / (13 : Rat))) = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((22216913185877495435857935155243051294984202897804740609420362337882151497793631759720458522826549439045319333656138123482791356545725 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (442602585563616795264318349466904888129410456174951189403189352813652339347391251798818557772612748427187378914018114579293902218341827392578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (349161799773106254851521886242294291089355347557406909566732071546358104556992053039212190077875401937393041160346988531809026153549942168225974867464619184425 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanH0) + ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) / (13 : Rat))) = N3.frac (349161799773106254851521886242294291089355347557406909566732071546358104556992053039212190077875401937393041160346988531809026153549942168225974867464619184425) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56061328463 : Int) * 1099511627776 - (112122656925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082P05AtanUp - q11EdgeS002G008082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((349161799773106254851521886242294291089355347557406909566732071546358104556992053039212190077875401937393041160346988531809026153549942168225974867464619184425 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanH0) + ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P05AtanUp - q11EdgeS002G008082P05AtanDown)) = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P05AtanSeries.lo = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_917a97031b984ef3
  have hBridge52 : q11EdgeS002G008082P05AtanSeries.hi = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfeeae4544bda568
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanH0) - ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) / (13 : Rat))) = q11EdgeS002G008082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanH0) + ((q11EdgeS002G008082P05AtanDown * q11EdgeS002G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P05AtanUp - q11EdgeS002G008082P05AtanDown)) = q11EdgeS002G008082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_634b10a494f72b52 : q11EdgeS002G008082P05AtanShifted.lo = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_568ea7fd716ffa15 : q11EdgeS002G008082P05AtanShifted.hi = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanShifted_exact : atanS q11EdgeS002G008082P05AtanReduced = q11EdgeS002G008082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P05AtanReduced q11EdgeS002G008082P05AtanRatio q11EdgeS002G008082P05AtanIndex q11EdgeS002G008082P05AtanSeries q11EdgeS002G008082P05AtanShifted
    q11EdgeS002G008082P05AtanIndex_exact q11EdgeS002G008082P05AtanRatio_exact q11EdgeS002G008082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05AtanSeries.lo = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_917a97031b984ef3
  have hBridge5 : q11EdgeS002G008082P05AtanSeries.hi = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfeeae4544bda568
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P05AtanSeries.lo) = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P05AtanSeries.hi) = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P05AtanShifted.lo = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_634b10a494f72b52
  have hBridge17 : q11EdgeS002G008082P05AtanShifted.hi = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_568ea7fd716ffa15
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P05AtanSeries.lo) = q11EdgeS002G008082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P05AtanSeries.hi) = q11EdgeS002G008082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_37468ad0c3a5ad87 : q11EdgeS002G008082P05AtanPositive.lo = N3.frac (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c76d62a69f37266 : q11EdgeS002G008082P05AtanPositive.hi = N3.frac (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P05AtanPositive_exact : atanP q11EdgeS002G008082P05AtanMagnitude = q11EdgeS002G008082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P05AtanMagnitude q11EdgeS002G008082P05AtanReduced q11EdgeS002G008082P05AtanShifted q11EdgeS002G008082P05AtanPositive
    q11EdgeS002G008082P05AtanReduced_exact q11EdgeS002G008082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05AtanMagnitude = N3.frac (123117889693759710923) (12554942175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12554942175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12554942174999999999 rfl
  have hInt7 : (1 : Int) * 12554942175000000000 < (123117889693759710923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110562947518759710922 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P05AtanShifted.lo = N3.frac (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_634b10a494f72b52
  have hBridge24 : q11EdgeS002G008082P05AtanShifted.hi = N3.frac (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_568ea7fd716ffa15
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (349161799776231125150388194465907269916378307029461256307539707668368120673577050149770775463615828346559596623477975289861554183068285591880942441056215650601 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P05AtanShifted.hi) = N3.frac (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (349161799773038094053345089255823586063537444204634980356481129063190013396658750578952691825098383879496058797089201675456267363904730907284350226046162153175 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P05AtanShifted.lo) = N3.frac (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P05AtanPositive.lo = N3.frac (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37468ad0c3a5ad87
  have hBridge46 : q11EdgeS002G008082P05AtanPositive.hi = N3.frac (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c76d62a69f37266
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P05AtanShifted.hi) = q11EdgeS002G008082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P05AtanShifted.lo) = q11EdgeS002G008082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P05AtanValue_exact : atanI q11EdgeS002G008082P05AtanArgument = q11EdgeS002G008082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P05AtanArgument q11EdgeS002G008082P05AtanMagnitude q11EdgeS002G008082P05AtanPositive q11EdgeS002G008082P05AtanValue
    q11EdgeS002G008082P05AtanMagnitude_exact q11EdgeS002G008082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05AtanArgument = N3.frac (123117889693759710923) (12554942175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12554942175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12554942174999999999 rfl
  have hInt7 : (0 : Int) * 12554942175000000000 ≤ (123117889693759710923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123117889693759710923 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P05AtanPositive.lo = N3.frac (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37468ad0c3a5ad87
  have hBridge10 : q11EdgeS002G008082P05AtanPositive.hi = N3.frac (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c76d62a69f37266
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1615372412701 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 256768176495055311332504561168505362209691243059529413163398959480066440094301812068456298441490135858821310512454850240833003729160705752658815193852573688901416527748661248 rfl
  have hInt13 : (481398513227444838749919227533043868547005855998333998128675048753217266125896898787005808101846607036865561902615736167058383433153295654935518981541425349818215755739312423 : Int) * 1099511627776 < ((1615372412701 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70898223355348489855815727483937312927194625749381372263878506466356552925806110875359037800332870271982446568713912867189643651082422091979370417843963911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P05AtanPositive.lo) = N3.frac (1615372412701) 1099511627776 := root129_rdn_cert (1615372412701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1615372412703 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263915356007323702356150992161048363290776223707765365854532815027374267424987943359711490424972644428358920783978222919596474451805795481278732789331583167319828135344603135 rfl
  have hInt17 : (481398513227749349926431207718987523052218932549249474210263349500496121360417614917971031934451022810018890161811451464589127112049316118100276709162441318004304938192326361 : Int) * 1099511627776 ≤ (1615372412703 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63751043843080098832169296491394311846109645101145419572744650919048725595119979584103845816850361702444836297190540188426172928437332363359452822364954432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G008082P05AtanPositive.hi) = N3.frac (1615372412703) 1099511627776 := root129_rup_cert (1615372412703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P05AtanValue.lo = N3.frac (1615372412701) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082P05AtanValue.hi = N3.frac (1615372412703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615372412701 : Int) * 1099511627776 = (1615372412701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P05AtanPositive.lo) = q11EdgeS002G008082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615372412703 : Int) * 1099511627776 = (1615372412703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P05AtanPositive.hi) = q11EdgeS002G008082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P05 : EV := ⟨⟨((-22271318121 : Rat) / 34359738368), ((-356341089935 : Rat) / 549755813888)⟩, ⟨((116450674887 : Rat) / 274877906944), ((465802699549 : Rat) / 1099511627776)⟩, ⟨((1615372412701 : Rat) / 1099511627776), ((1615372412703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P05AtU_exact : edge q11EdgeS002G008082P05U q11EdgeS002G008082Y = q11EdgeS002G008082P05 := by
  refine q11Edge082_exact q11EdgeS002G008082P05U q11EdgeS002G008082Y q11EdgeS002G008082P05LogArgument q11EdgeS002G008082P05AtanArgument q11EdgeS002G008082P05LogValue q11EdgeS002G008082P05AtanValue q11EdgeS002G008082P05
    q11EdgeS002G008082P05LogArgument_exact q11EdgeS002G008082P05AtanArgument_exact q11EdgeS002G008082P05LogValue_exact q11EdgeS002G008082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P05U = N3.frac (3816654580506551038613) (2511554252334616622500) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (2511554252334616622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2511554252334616622499 rfl
  have hInt18 : (0 : Int) * 2511554252334616622500 ≤ (3816654580506551038613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3816654580506551038613 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P05LogValue.lo = N3.frac (116450674887) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G008082P05LogValue.hi = N3.frac (465802699549) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116450674887 : Int) * (274877906944 : Int) = (116450674887 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) = N3.frac (116450674887) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (465802699549 : Int) * (1099511627776 : Int) = (465802699549 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) = N3.frac (465802699549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P05AtanValue.lo = N3.frac (1615372412701) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082P05AtanValue.hi = N3.frac (1615372412703) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116450674887 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158427232057 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) - (1 : Rat)) = N3.frac (-158427232057) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3816654580506551038613 : Int) * (-158427232057 : Int) * (690370776058042242709470576640000 : Int) = (-604662020907323350003056118416941 : Int) * 2511554252334616622500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) - (1 : Rat))) = N3.frac (-604662020907323350003056118416941) (690370776058042242709470576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1615372412701 : Int) * (8629634700725528033868382208 : Int) = (1964712888153406273452890625 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.lo) = N3.frac (1964712888153406273452890625) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-604662020907323350003056118416941 : Int) * 8629634700725528033868382208 + (1964712888153406273452890625 : Int) * 690370776058042242709470576640000) * (690370776058042242709470576640000 : Int) = (-447484989855050848126824868416941 : Int) * 690370776058042242709470576640000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.lo)) = N3.frac (-447484989855050848126824868416941) (690370776058042242709470576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((465802699549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633708928227 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) - (1 : Rat)) = N3.frac (-633708928227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3816654580506551038613 : Int) * (-633708928227 : Int) * (2761483104232168970837882306560000 : Int) = (-2418648083625476745431717922629151 : Int) * 2511554252334616622500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2418648083625476745431717922629151) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1615372412703 : Int) * (8629634700725528033868382208 : Int) = (1964712888155838793499296875 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.hi) = N3.frac (1964712888155838793499296875) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2418648083625476745431717922629151 : Int) * 8629634700725528033868382208 + (1964712888155838793499296875 : Int) * 2761483104232168970837882306560000) * (2761483104232168970837882306560000 : Int) = (-1789939959415608331511942922629151 : Int) * 2761483104232168970837882306560000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.hi)) = N3.frac (-1789939959415608331511942922629151) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690370776058042242709470576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-712682179872 : Int) * 690370776058042242709470576640000 ≤ (-447484989855050848126824868416941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116088411670618575252230225526784 rfl
  have hInt80 : (-447484989855050848126824868416941 : Int) * 1099511627776 < ((-712682179872 : Int)+1) * 690370776058042242709470576640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574282364387423667457240351113215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.lo))) = N3.frac (-712682179872) 1099511627776 := root129_rdn_cert (-712682179872 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2761483104232168970837882306560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-712682179870 : Int)-1) * 2761483104232168970837882306560000 < (-1789939959415608331511942922629151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2755193537184793540141641654861823 rfl
  have hInt84 : (-1789939959415608331511942922629151 : Int) * 1099511627776 ≤ (-712682179870 : Int) * 2761483104232168970837882306560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6289567047375430696240651698176 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.hi))) = N3.frac (-712682179870) 1099511627776 := root129_rup_cert (-712682179870 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P05.g.lo = N3.frac (-22271318121) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-712682179872 : Int) * 34359738368 = (-22271318121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.lo))) = q11EdgeS002G008082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P05.g.hi = N3.frac (-356341089935) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-712682179870 : Int) * 549755813888 = (-356341089935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P05AtanValue.hi))) = q11EdgeS002G008082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P05.l.lo = N3.frac (116450674887) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116450674887 : Int) * 274877906944 = (116450674887 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.lo) = q11EdgeS002G008082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P05.l.hi = N3.frac (465802699549) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (465802699549 : Int) * 1099511627776 = (465802699549 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P05LogValue.hi) = q11EdgeS002G008082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P05.a.lo = N3.frac (1615372412701) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615372412701 : Int) * 1099511627776 = (1615372412701 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082P05AtanValue.lo = q11EdgeS002G008082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P05.a.hi = N3.frac (1615372412703) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615372412703 : Int) * 1099511627776 = (1615372412703 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P05AtanValue.hi = q11EdgeS002G008082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P05_exact : edge (q11EdgeS002G008082X - pinnedEdge 5) q11EdgeS002G008082Y = q11EdgeS002G008082P05 := by
  rw [q11EdgeS002G008082P05U_exact]
  exact q11EdgeS002G008082P05AtU_exact

end Li2Lean.P0.Q11Data
end
