/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P06U : Rat := ((6937756665640298151609 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082P06LogArgument : Rat := ((50280882912946214154937522170923901949288881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082P06AtanArgument : Rat := ((2312585555213432717203 : Rat) / 488582457650000000000)
theorem q11EdgeS003G017082P06U_exact : q11EdgeS003G017082X - pinnedEdge 6 = q11EdgeS003G017082P06U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (32 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (6937756665640298151609 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 6) = N3.frac (6937756665640298151609) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P06U = N3.frac (6937756665640298151609) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6937756665640298151609 : Int) * 5081936475708313205000 = (6937756665640298151609 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 6) = q11EdgeS003G017082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P06LogArgument_exact : q11EdgeS003G017082P06U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P06LogArgument := by
  have hBridge1 : q11EdgeS003G017082P06U = N3.frac (6937756665640298151609) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6937756665640298151609 : Int) * (6937756665640298151609 : Int) * (25826078343134631049929012346377372025000000 : Int) = (48132467551636387763235022170923901949288881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082P06U * q11EdgeS003G017082P06U) = N3.frac (48132467551636387763235022170923901949288881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06U ^ 2) = (q11EdgeS003G017082P06U * q11EdgeS003G017082P06U) := pow_two q11EdgeS003G017082P06U
  have hBridge8 : (q11EdgeS003G017082P06U ^ 2) = N3.frac (48132467551636387763235022170923901949288881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48132467551636387763235022170923901949288881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (50280882912946214154937522170923901949288881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P06U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (50280882912946214154937522170923901949288881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P06LogArgument = N3.frac (50280882912946214154937522170923901949288881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50280882912946214154937522170923901949288881 : Int) * 25826078343134631049929012346377372025000000 = (50280882912946214154937522170923901949288881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P06U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P06AtanArgument_exact : q11EdgeS003G017082P06U / q11EdgeS003G017082Y = q11EdgeS003G017082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P06U = N3.frac (6937756665640298151609) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6937756665640298151609 : Int) * 1016387295141662641 * (488582457650000000000 : Int) = (2312585555213432717203 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P06U / q11EdgeS003G017082Y) = N3.frac (2312585555213432717203) (488582457650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P06AtanArgument = N3.frac (2312585555213432717203) (488582457650000000000) := rfl
  have hInt10 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2312585555213432717203 : Int) * 488582457650000000000 = (2312585555213432717203 : Int) * 488582457650000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P06U / q11EdgeS003G017082Y) = q11EdgeS003G017082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P06LogK : Int := 1
def q11EdgeS003G017082P06LogDown : Rat := ((535160765439 : Rat) / 549755813888)
def q11EdgeS003G017082P06LogUp : Rat := ((1070321530879 : Rat) / 1099511627776)
def q11EdgeS003G017082P06LogY : Rat := ((-14595048449 : Rat) / 1084916579327)
theorem q11EdgeS003G017082P06LogK_exact : logRed q11EdgeS003G017082P06LogArgument = q11EdgeS003G017082P06LogK := by
  have hBridge1 : q11EdgeS003G017082P06LogArgument = N3.frac (50280882912946214154937522170923901949288881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12264926132702073737150144607666559444146479 : Int) * 50280882912946214154937522170923901949288881 + (23878627897768411324164538645616079539047522 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P06LogArgument.num = (50280882912946214154937522170923901949288881 : Int) ∧ q11EdgeS003G017082P06LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (-12264926132702073737150144607666559444146479) (23878627897768411324164538645616079539047522) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50280882912946214154937522170923901949288881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50280882912946214154937522170923901949288881 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50280882912946214154937522170923901949288881 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51652156686269262099858024692754744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50280882912946214154937522170923901949288881 : Int) * 1 * (51652156686269262099858024692754744050000000 : Int) = (50280882912946214154937522170923901949288881 : Int) * 25826078343134631049929012346377372025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P06LogArgument / pow2z (1 : Int)) = N3.frac (50280882912946214154937522170923901949288881) (51652156686269262099858024692754744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51652156686269262099858024692754744050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51652156686269262099858024692754744049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50280882912946214154937522170923901949288881 : Int) * 3 ≤ (4 : Int) * 51652156686269262099858024692754744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55765978006238405934619532258247270352133357 rfl
  have hBridge42 : (q11EdgeS003G017082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51652156686269262099858024692754744050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51652156686269262099858024692754744049999999 rfl
  have hInt45 : (2 : Int) * 51652156686269262099858024692754744050000000 ≤ (50280882912946214154937522170923901949288881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47538335366300118265096517127262217747866643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50280882912946214154937522170923901949288881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G017082P06LogDown_exact : rdn (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK) = q11EdgeS003G017082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogArgument = N3.frac (50280882912946214154937522170923901949288881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51652156686269262099858024692754744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50280882912946214154937522170923901949288881 : Int) * 1 * (51652156686269262099858024692754744050000000 : Int) = (50280882912946214154937522170923901949288881 : Int) * 25826078343134631049929012346377372025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK) = N3.frac (50280882912946214154937522170923901949288881) (51652156686269262099858024692754744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51652156686269262099858024692754744050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1070321530878 : Int) * 51652156686269262099858024692754744050000000 ≤ (50280882912946214154937522170923901949288881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29916256196581374130245483494975178067558656 rfl
  have hInt18 : (50280882912946214154937522170923901949288881 : Int) * 1099511627776 < ((1070321530878 : Int)+1) * 51652156686269262099858024692754744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21735900489687887969612541197779565982441343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK)) = N3.frac (1070321530878) 1099511627776 := root129_rdn_cert (1070321530878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P06LogDown = N3.frac (535160765439) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1070321530878 : Int) * 549755813888 = (535160765439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK)) = q11EdgeS003G017082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P06LogUp_exact : rup (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK) = q11EdgeS003G017082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogArgument = N3.frac (50280882912946214154937522170923901949288881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51652156686269262099858024692754744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50280882912946214154937522170923901949288881 : Int) * 1 * (51652156686269262099858024692754744050000000 : Int) = (50280882912946214154937522170923901949288881 : Int) * 25826078343134631049929012346377372025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK) = N3.frac (50280882912946214154937522170923901949288881) (51652156686269262099858024692754744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51652156686269262099858024692754744050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1070321530879 : Int)-1) * 51652156686269262099858024692754744050000000 < (50280882912946214154937522170923901949288881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29916256196581374130245483494975178067558655 rfl
  have hInt18 : (50280882912946214154937522170923901949288881 : Int) * 1099511627776 ≤ (1070321530879 : Int) * 51652156686269262099858024692754744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21735900489687887969612541197779565982441344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK)) = N3.frac (1070321530879) 1099511627776 := root129_rup_cert (1070321530879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P06LogUp = N3.frac (1070321530879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1070321530879 : Int) * 1099511627776 = (1070321530879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P06LogArgument / pow2z q11EdgeS003G017082P06LogK)) = q11EdgeS003G017082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P06LogY_exact : logCoordinate q11EdgeS003G017082P06LogDown = q11EdgeS003G017082P06LogY := by
  have hBridge1 : q11EdgeS003G017082P06LogDown = N3.frac (535160765439) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((535160765439 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-14595048449 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P06LogDown - (1 : Rat)) = N3.frac (-14595048449) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((535160765439 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1084916579327 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P06LogDown + (1 : Rat)) = N3.frac (1084916579327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14595048449 : Int) * 549755813888 * (1084916579327 : Int) = (-14595048449 : Int) * 549755813888 * (1084916579327 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P06LogDown - (1 : Rat)) / (q11EdgeS003G017082P06LogDown + (1 : Rat))) = N3.frac (-14595048449) (1084916579327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P06LogDown = ((q11EdgeS003G017082P06LogDown - (1 : Rat)) / (q11EdgeS003G017082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P06LogDown = N3.frac (-14595048449) (1084916579327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt23 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14595048449 : Int) * 1084916579327 = (-14595048449 : Int) * 1084916579327 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P06LogDown = q11EdgeS003G017082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P06LogH0 : Rat := ((1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956 : Rat) / 1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255)
def q11EdgeS003G017082P06LogH1 : Rat := ((316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101 : Rat) / 950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095)
def q11EdgeS003G017082P06LogH2 : Rat := ((161461660713497212969527458523562133226466876071941194376416029035152287136 : Rat) / 807203943400706191819073457239766417318456153955403482733042401990751939055)
def q11EdgeS003G017082P06LogH3 : Rat := ((19596732923729462603088732768745420466477135035865 : Rat) / 137157821509767520882880859642542579197740890665059)
def q11EdgeS003G017082P06LogH4 : Rat := ((12949400964037643437252628 : Rat) / 116527354425761269693519971)
def q11EdgeS003G017082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P06LogP1 : Rat := ((213015439228657305601 : Rat) / 1177043984098598683772929)
def q11EdgeS003G017082P06LogP2 : Rat := ((45375577349777793718592511082709105971201 : Rat) / 1385432540502702231140210703460026052502433239041)
def q11EdgeS003G017082P06LogP3 : Rat := ((9665698539416830538307380858151391519981897803281400961996801 : Rat) / 1630715037173143821856714055029831146097891220111926227743520004021721089)
def q11EdgeS003G017082P06LogP4 : Rat := ((2058943019825667545880726615159895515246041595327023970447636761977356913441382401 : Rat) / 1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681)
def q11EdgeS003G017082P06LogP5 : Rat := ((438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001 : Rat) / 2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649)
def q11EdgeS003G017082P06LogP6 : Rat := ((93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601 : Rat) / 2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921)
theorem q11EdgeS003G017082P06LogH6_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 6 0 = q11EdgeS003G017082P06LogH6 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P06LogH5_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 5 1 = q11EdgeS003G017082P06LogH5 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (213015439228657305601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1177043984098598683772929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH6)) = q11EdgeS003G017082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 5 0 q11EdgeS003G017082P06LogH6 q11EdgeS003G017082P06LogH5 q11EdgeS003G017082P06LogH6_exact hBridge32
theorem q11EdgeS003G017082P06LogH4_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 4 2 = q11EdgeS003G017082P06LogH4 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH4 = N3.frac (12949400964037643437252628) (116527354425761269693519971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12947483825084585521502219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (213015439228657305601 : Int) * (1 : Int) * (12947483825084585521502219 : Int) = (213015439228657305601 : Int) * 1177043984098598683772929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH5) = N3.frac (213015439228657305601) (12947483825084585521502219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12947483825084585521502219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116527354425761269693519971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12947483825084585521502219 + (213015439228657305601 : Int) * 9) * (116527354425761269693519971 : Int) = (12949400964037643437252628 : Int) * 9 * 12947483825084585521502219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH5)) = N3.frac (12949400964037643437252628) (116527354425761269693519971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116527354425761269693519971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116527354425761269693519971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12949400964037643437252628 : Int) * 116527354425761269693519971 = (12949400964037643437252628 : Int) * 116527354425761269693519971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH5)) = q11EdgeS003G017082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 4 1 q11EdgeS003G017082P06LogH5 q11EdgeS003G017082P06LogH4 q11EdgeS003G017082P06LogH5_exact hBridge32
theorem q11EdgeS003G017082P06LogH3_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 3 3 = q11EdgeS003G017082P06LogH3 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH3 = N3.frac (19596732923729462603088732768745420466477135035865) (137157821509767520882880859642542579197740890665059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P06LogH4 = N3.frac (12949400964037643437252628) (116527354425761269693519971) := rfl
  have hInt19 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116527354425761269693519971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137157821509767520882880859642542579197740890665059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (213015439228657305601 : Int) * (12949400964037643437252628 : Int) * (137157821509767520882880859642542579197740890665059 : Int) = (2758422334102476962895676953623438228436369428 : Int) * 1177043984098598683772929 * 116527354425761269693519971 := rfl
  have hBridge23 : ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH4) = N3.frac (2758422334102476962895676953623438228436369428) (137157821509767520882880859642542579197740890665059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137157821509767520882880859642542579197740890665059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137157821509767520882880859642542579197740890665059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137157821509767520882880859642542579197740890665059 + (2758422334102476962895676953623438228436369428 : Int) * 7) * (137157821509767520882880859642542579197740890665059 : Int) = (19596732923729462603088732768745420466477135035865 : Int) * 7 * 137157821509767520882880859642542579197740890665059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH4)) = N3.frac (19596732923729462603088732768745420466477135035865) (137157821509767520882880859642542579197740890665059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137157821509767520882880859642542579197740890665059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137157821509767520882880859642542579197740890665059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19596732923729462603088732768745420466477135035865 : Int) * 137157821509767520882880859642542579197740890665059 = (19596732923729462603088732768745420466477135035865 : Int) * 137157821509767520882880859642542579197740890665059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH4)) = q11EdgeS003G017082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 3 2 q11EdgeS003G017082P06LogH4 q11EdgeS003G017082P06LogH3 q11EdgeS003G017082P06LogH4_exact hBridge32
theorem q11EdgeS003G017082P06LogH2_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 2 4 = q11EdgeS003G017082P06LogH2 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH2 = N3.frac (161461660713497212969527458523562133226466876071941194376416029035152287136) (807203943400706191819073457239766417318456153955403482733042401990751939055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P06LogH3 = N3.frac (19596732923729462603088732768745420466477135035865) (137157821509767520882880859642542579197740890665059) := rfl
  have hInt19 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137157821509767520882880859642542579197740890665059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161440788680141238363814691447953283463691230791080696546608480398150387811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (213015439228657305601 : Int) * (19596732923729462603088732768745420466477135035865 : Int) * (161440788680141238363814691447953283463691230791080696546608480398150387811 : Int) = (4174406671194921142553415121769952555129056172099565961509727400379865 : Int) * 1177043984098598683772929 * 137157821509767520882880859642542579197740890665059 := rfl
  have hBridge23 : ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH3) = N3.frac (4174406671194921142553415121769952555129056172099565961509727400379865) (161440788680141238363814691447953283463691230791080696546608480398150387811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161440788680141238363814691447953283463691230791080696546608480398150387811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (807203943400706191819073457239766417318456153955403482733042401990751939055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161440788680141238363814691447953283463691230791080696546608480398150387811 + (4174406671194921142553415121769952555129056172099565961509727400379865 : Int) * 5) * (807203943400706191819073457239766417318456153955403482733042401990751939055 : Int) = (161461660713497212969527458523562133226466876071941194376416029035152287136 : Int) * 5 * 161440788680141238363814691447953283463691230791080696546608480398150387811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH3)) = N3.frac (161461660713497212969527458523562133226466876071941194376416029035152287136) (807203943400706191819073457239766417318456153955403482733042401990751939055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (807203943400706191819073457239766417318456153955403482733042401990751939055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (807203943400706191819073457239766417318456153955403482733042401990751939055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161461660713497212969527458523562133226466876071941194376416029035152287136 : Int) * 807203943400706191819073457239766417318456153955403482733042401990751939055 = (161461660713497212969527458523562133226466876071941194376416029035152287136 : Int) * 807203943400706191819073457239766417318456153955403482733042401990751939055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH3)) = q11EdgeS003G017082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 2 3 q11EdgeS003G017082P06LogH3 q11EdgeS003G017082P06LogH2 q11EdgeS003G017082P06LogH3_exact hBridge32
theorem q11EdgeS003G017082P06LogH1_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 1 5 = q11EdgeS003G017082P06LogH1 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH1 = N3.frac (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101) (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P06LogH2 = N3.frac (161461660713497212969527458523562133226466876071941194376416029035152287136) (807203943400706191819073457239766417318456153955403482733042401990751939055) := rfl
  have hInt19 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (807203943400706191819073457239766417318456153955403482733042401990751939055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (213015439228657305601 : Int) * (161461660713497212969527458523562133226466876071941194376416029035152287136 : Int) * (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) = (34393826575474050342591493131385900437195326981698861725762243815388813454334798395230453048736 : Int) * 1177043984098598683772929 * 807203943400706191819073457239766417318456153955403482733042401990751939055 := rfl
  have hBridge23 : ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH2) = N3.frac (34393826575474050342591493131385900437195326981698861725762243815388813454334798395230453048736) (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 + (34393826575474050342591493131385900437195326981698861725762243815388813454334798395230453048736 : Int) * 3) * (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) = (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101 : Int) * 3 * 950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH2)) = N3.frac (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101) (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101 : Int) * 950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 = (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101 : Int) * 950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH2)) = q11EdgeS003G017082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 1 4 q11EdgeS003G017082P06LogH2 q11EdgeS003G017082P06LogH1 q11EdgeS003G017082P06LogH2_exact hBridge32
theorem q11EdgeS003G017082P06LogH0_exact : hsum (q11EdgeS003G017082P06LogY ^ 2) 0 6 = q11EdgeS003G017082P06LogH0 := by
  have hBridge1 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt2 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge6 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge8 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P06LogH0 = N3.frac (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956) (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P06LogH1 = N3.frac (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101) (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095) := rfl
  have hInt19 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (213015439228657305601 : Int) * (316739242333397797646281904109870972690618742122678051924512581587752546622065949871338287141996101 : Int) * (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) = (67470348826600857957312843066826309330496107418087992029688249179377045293147525250522852902767300144682630347507461701 : Int) * 1177043984098598683772929 * 950114545520466970787817937850218760370544640387089059188360458031811473425834845218829170066842095 := rfl
  have hBridge23 : ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH1) = N3.frac (67470348826600857957312843066826309330496107418087992029688249179377045293147525250522852902767300144682630347507461701) (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 + (67470348826600857957312843066826309330496107418087992029688249179377045293147525250522852902767300144682630347507461701 : Int) * 1) * (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) = (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956 : Int) * 1 * 1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH1)) = N3.frac (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956) (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956 : Int) * 1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 = (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956 : Int) * 1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P06LogY ^ 2) * q11EdgeS003G017082P06LogH1)) = q11EdgeS003G017082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 0 5 q11EdgeS003G017082P06LogH1 q11EdgeS003G017082P06LogH0 q11EdgeS003G017082P06LogH1_exact hBridge32
theorem q11EdgeS003G017082P06LogP0_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P06LogP0 := by
  have hBridge1 : q11EdgeS003G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P06LogP1_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P06LogP1 := by
  have hBridge1 : q11EdgeS003G017082P06LogP1 = N3.frac (213015439228657305601) (1177043984098598683772929) := rfl
  have hBridge2 : q11EdgeS003G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt4 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge8 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge10 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (213015439228657305601 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1 * 1177043984098598683772929 := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogP0 * (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213015439228657305601 : Int) * 1177043984098598683772929 = (213015439228657305601 : Int) * 1177043984098598683772929 := rfl
  have hBridge19 : (q11EdgeS003G017082P06LogP0 * (q11EdgeS003G017082P06LogY ^ 2)) = q11EdgeS003G017082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 0 q11EdgeS003G017082P06LogP0 q11EdgeS003G017082P06LogP1 q11EdgeS003G017082P06LogP0_exact hBridge19
theorem q11EdgeS003G017082P06LogP2_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P06LogP2 := by
  have hBridge1 : q11EdgeS003G017082P06LogP2 = N3.frac (45375577349777793718592511082709105971201) (1385432540502702231140210703460026052502433239041) := rfl
  have hBridge2 : q11EdgeS003G017082P06LogP1 = N3.frac (213015439228657305601) (1177043984098598683772929) := rfl
  have hBridge3 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt4 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge8 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge10 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge9.trans hBridge8
  have hInt11 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1385432540502702231140210703460026052502433239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213015439228657305601 : Int) * (213015439228657305601 : Int) * (1385432540502702231140210703460026052502433239041 : Int) = (45375577349777793718592511082709105971201 : Int) * 1177043984098598683772929 * 1177043984098598683772929 := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogP1 * (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (45375577349777793718592511082709105971201) (1385432540502702231140210703460026052502433239041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1385432540502702231140210703460026052502433239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1385432540502702231140210703460026052502433239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45375577349777793718592511082709105971201 : Int) * 1385432540502702231140210703460026052502433239041 = (45375577349777793718592511082709105971201 : Int) * 1385432540502702231140210703460026052502433239041 := rfl
  have hBridge19 : (q11EdgeS003G017082P06LogP1 * (q11EdgeS003G017082P06LogY ^ 2)) = q11EdgeS003G017082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 1 q11EdgeS003G017082P06LogP1 q11EdgeS003G017082P06LogP2 q11EdgeS003G017082P06LogP1_exact hBridge19
theorem q11EdgeS003G017082P06LogP3_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P06LogP3 := by
  have hBridge1 : q11EdgeS003G017082P06LogP3 = N3.frac (9665698539416830538307380858151391519981897803281400961996801) (1630715037173143821856714055029831146097891220111926227743520004021721089) := rfl
  have hBridge2 : q11EdgeS003G017082P06LogP2 = N3.frac (45375577349777793718592511082709105971201) (1385432540502702231140210703460026052502433239041) := rfl
  have hBridge3 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt4 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge8 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge10 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge9.trans hBridge8
  have hInt11 : (1385432540502702231140210703460026052502433239041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1630715037173143821856714055029831146097891220111926227743520004021721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45375577349777793718592511082709105971201 : Int) * (213015439228657305601 : Int) * (1630715037173143821856714055029831146097891220111926227743520004021721089 : Int) = (9665698539416830538307380858151391519981897803281400961996801 : Int) * 1385432540502702231140210703460026052502433239041 * 1177043984098598683772929 := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogP2 * (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (9665698539416830538307380858151391519981897803281400961996801) (1630715037173143821856714055029831146097891220111926227743520004021721089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1630715037173143821856714055029831146097891220111926227743520004021721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1630715037173143821856714055029831146097891220111926227743520004021721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9665698539416830538307380858151391519981897803281400961996801 : Int) * 1630715037173143821856714055029831146097891220111926227743520004021721089 = (9665698539416830538307380858151391519981897803281400961996801 : Int) * 1630715037173143821856714055029831146097891220111926227743520004021721089 := rfl
  have hBridge19 : (q11EdgeS003G017082P06LogP2 * (q11EdgeS003G017082P06LogY ^ 2)) = q11EdgeS003G017082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 2 q11EdgeS003G017082P06LogP2 q11EdgeS003G017082P06LogP3 q11EdgeS003G017082P06LogP2_exact hBridge19
theorem q11EdgeS003G017082P06LogP4_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P06LogP4 := by
  have hBridge1 : q11EdgeS003G017082P06LogP4 = N3.frac (2058943019825667545880726615159895515246041595327023970447636761977356913441382401) (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681) := rfl
  have hBridge2 : q11EdgeS003G017082P06LogP3 = N3.frac (9665698539416830538307380858151391519981897803281400961996801) (1630715037173143821856714055029831146097891220111926227743520004021721089) := rfl
  have hBridge3 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt4 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge8 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge10 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge9.trans hBridge8
  have hInt11 : (1630715037173143821856714055029831146097891220111926227743520004021721089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9665698539416830538307380858151391519981897803281400961996801 : Int) * (213015439228657305601 : Int) * (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 : Int) = (2058943019825667545880726615159895515246041595327023970447636761977356913441382401 : Int) * 1630715037173143821856714055029831146097891220111926227743520004021721089 * 1177043984098598683772929 := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogP3 * (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (2058943019825667545880726615159895515246041595327023970447636761977356913441382401) (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058943019825667545880726615159895515246041595327023970447636761977356913441382401 : Int) * 1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 = (2058943019825667545880726615159895515246041595327023970447636761977356913441382401 : Int) * 1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 := rfl
  have hBridge19 : (q11EdgeS003G017082P06LogP3 * (q11EdgeS003G017082P06LogY ^ 2)) = q11EdgeS003G017082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 3 q11EdgeS003G017082P06LogP3 q11EdgeS003G017082P06LogP4 q11EdgeS003G017082P06LogP3_exact hBridge19
theorem q11EdgeS003G017082P06LogP5_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P06LogP5 := by
  have hBridge1 : q11EdgeS003G017082P06LogP5 = N3.frac (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001) (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649) := rfl
  have hBridge2 : q11EdgeS003G017082P06LogP4 = N3.frac (2058943019825667545880726615159895515246041595327023970447636761977356913441382401) (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681) := rfl
  have hBridge3 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt4 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge8 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge10 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge9.trans hBridge8
  have hInt11 : (1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2058943019825667545880726615159895515246041595327023970447636761977356913441382401 : Int) * (213015439228657305601 : Int) * (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 : Int) = (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001 : Int) * 1919423324283771658157207955252967192667766950276947594319920117235982774597646151957230646599681 * 1177043984098598683772929 := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogP4 * (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001) (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001 : Int) * 2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 = (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001 : Int) * 2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 := rfl
  have hBridge19 : (q11EdgeS003G017082P06LogP4 * (q11EdgeS003G017082P06LogY ^ 2)) = q11EdgeS003G017082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 4 q11EdgeS003G017082P06LogP4 q11EdgeS003G017082P06LogP5 q11EdgeS003G017082P06LogP4_exact hBridge19
theorem q11EdgeS003G017082P06LogP6_exact : (q11EdgeS003G017082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P06LogP6 := by
  have hBridge1 : q11EdgeS003G017082P06LogP6 = N3.frac (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601) (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921) := rfl
  have hBridge2 : q11EdgeS003G017082P06LogP5 = N3.frac (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001) (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649) := rfl
  have hBridge3 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hInt4 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge8 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge10 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge9.trans hBridge8
  have hInt11 : (2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438586651714942639053159087349546192712817291749689847396675264909642862828099669714905319265360128001 : Int) * (213015439228657305601 : Int) * (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 : Int) = (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601 : Int) * 2259245676786747152441085904349804487591822084222478056887272504523761464522562461803112853350569434037221301265767835649 * 1177043984098598683772929 := rfl
  have hBridge15 : (q11EdgeS003G017082P06LogP5 * (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601) (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601 : Int) * 2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 = (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601 : Int) * 2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 := rfl
  have hBridge19 : (q11EdgeS003G017082P06LogP5 * (q11EdgeS003G017082P06LogY ^ 2)) = q11EdgeS003G017082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06LogY ^ 2) 5 q11EdgeS003G017082P06LogP5 q11EdgeS003G017082P06LogP6 q11EdgeS003G017082P06LogP5_exact hBridge19
def q11EdgeS003G017082P06LogPositive : QI := ⟨((366269408867 : Rat) / 549755813888), ((91567352217 : Rat) / 137438953472)⟩
theorem q11EdgeS003G017082P06LogPositive_exact : logPos q11EdgeS003G017082P06LogArgument q11EdgeS003G017082P06LogK = q11EdgeS003G017082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P06LogArgument q11EdgeS003G017082P06LogK q11EdgeS003G017082P06LogDown q11EdgeS003G017082P06LogUp q11EdgeS003G017082P06LogY q11EdgeS003G017082P06LogH0 q11EdgeS003G017082P06LogP6 q11EdgeS003G017082P06LogPositive
    q11EdgeS003G017082P06LogDown_exact q11EdgeS003G017082P06LogUp_exact q11EdgeS003G017082P06LogY_exact q11EdgeS003G017082P06LogH0_exact q11EdgeS003G017082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P06LogDown = N3.frac (535160765439) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082P06LogUp = N3.frac (1070321530879) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P06LogY = N3.frac (-14595048449) (1084916579327) := rfl
  have hBridge7 : q11EdgeS003G017082P06LogH0 = N3.frac (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956) (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255) := rfl
  have hBridge8 : q11EdgeS003G017082P06LogP6 = N3.frac (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601) (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (535160765439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535160765438 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1084916579327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084916579326 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14595048449 : Int) * 1 < (0 : Int) * 1084916579327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14595048448 rfl
  have hBridge16 : q11EdgeS003G017082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082P06LogY) = N3.frac (14595048449) (1084916579327) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14595048449) (1084916579327))
  have hInt18 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14595048449 : Int) * (1118394080358266441316294835496220047667282427797544726151229577988441301983961566117791385261434637148569226756902586107956 : Int) * (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) = (-16323015787903697988662138457235816552069076465871509641421632991663124764448558878443082108765463060430103075547460389419012164360244 : Int) * 1084916579327 * 1118326610009439840458337522653153221357951931690126638159199889739261924938668418592540862408531869848424544126555078646255 := rfl
  have hBridge22 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0) = N3.frac (-16323015787903697988662138457235816552069076465871509641421632991663124764448558878443082108765463060430103075547460389419012164360244) (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16323015787903697988662138457235816552069076465871509641421632991663124764448558878443082108765463060430103075547460389419012164360244 : Int) * (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) = (-32646031575807395977324276914471633104138152931743019282843265983326249528897117756886164217530926120860206151094920778838024328720488 : Int) * 1 * 1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) = N3.frac (-32646031575807395977324276914471633104138152931743019282843265983326249528897117756886164217530926120860206151094920778838024328720488) (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2885044377837828650792351848103494669934066330642326834175164450236798438578000561215572264586592013494903764305972340750296033201183567340464429071226375167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14595048449 : Int) * (93425728254884651171430217084766563412054813224651963666331796128317500078346272417528870734834115291269131040645134233601 : Int) * (2885044377837828650792351848103494669934066330642326834175164450236798438578000561215572264586592013494903764305972340750296033201183567340464429071226375167 : Int) = (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * 1084916579327 * 2659231532462607836760764520939931798744047612579642646295684734759786107307288650186706084040346408987552662855051291456662550360800517707345921 := rfl
  have hBridge32 : ((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) = N3.frac (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849) (2885044377837828650792351848103494669934066330642326834175164450236798438578000561215572264586592013494903764305972340750296033201183567340464429071226375167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1084916579327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14595048449 : Int) * (-14595048449 : Int) * (1177043984098598683772929 : Int) = (213015439228657305601 : Int) * 1084916579327 * 1084916579327 := rfl
  have hBridge37 : (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) = N3.frac (213015439228657305601) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082P06LogY ^ 2) = (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogY) := pow_two q11EdgeS003G017082P06LogY
  have hBridge39 : (q11EdgeS003G017082P06LogY ^ 2) = N3.frac (213015439228657305601) (1177043984098598683772929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1177043984098598683772929 - (213015439228657305601 : Int) * 1) * (1177043984098598683772929 : Int) = (1176830968659370026467328 : Int) * 1 * 1177043984098598683772929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2)) = N3.frac (1176830968659370026467328) (1177043984098598683772929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2885044377837828650792351848103494669934066330642326834175164450236798438578000561215572264586592013494903764305972340750296033201183567340464429071226375167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1177043984098598683772929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2884522257166348448057759360720713579125829113534036612508930504407081922792430303488778211021027844706541047839573084792442217411408542087910144043483398144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1176830968659370026467328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * 1177043984098598683772929 * (2884522257166348448057759360720713579125829113534036612508930504407081922792430303488778211021027844706541047839573084792442217411408542087910144043483398144 : Int) = (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * 2885044377837828650792351848103494669934066330642326834175164450236798438578000561215572264586592013494903764305972340750296033201183567340464429071226375167 * (1176830968659370026467328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))) = N3.frac (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849) (2884522257166348448057759360720713579125829113534036612508930504407081922792430303488778211021027844706541047839573084792442217411408542087910144043483398144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2884522257166348448057759360720713579125829113534036612508930504407081922792430303488778211021027844706541047839573084792442217411408542087910144043483398144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * (1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 : Int) = (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * 1 * 2884522257166348448057759360720713579125829113534036612508930504407081922792430303488778211021027844706541047839573084792442217411408542087910144043483398144 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2)))) = N3.frac (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849) (1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G017082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G017082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1070321530879 : Int) * 549755813888 - (535160765439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G017082P06LogUp - q11EdgeS003G017082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1070321530878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (535160765439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1070321530878 : Int) = (1 : Int) * 1099511627776 * (535160765439 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082P06LogUp - q11EdgeS003G017082P06LogDown) / q11EdgeS003G017082P06LogDown) = N3.frac (1) (1070321530878) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26441454024024860773862794139939874475320100207395335614665196290398250958930611115313800267692755243143292938529419943930720326271244969139176320398597816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32646031575807395977324276914471633104138152931743019282843265983326249528897117756886164217530926120860206151094920778838024328720488 : Int) * 1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 - (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * 1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385) * (26441454024024860773862794139939874475320100207395335614665196290398250958930611115313800267692755243143292938529419943930720326271244969139176320398597816320 : Int) = (-711460388189662923958306167953281265546459508373262116283975513178035746677452332505293686909936285701526855988917308240530554296889473438692461346535624381 : Int) * 1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 * 1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) = N3.frac (-711460388189662923958306167953281265546459508373262116283975513178035746677452332505293686909936285701526855988917308240530554296889473438692461346535624381) (26441454024024860773862794139939874475320100207395335614665196290398250958930611115313800267692755243143292938529419943930720326271244969139176320398597816320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26441454024024860773862794139939874475320100207395335614665196290398250958930611115313800267692755243143292938529419943930720326271244969139176320398597816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2521653559114919736276893056863772819072732945193799554316062573470902534382878409892444636124873661341027540066663736718246491076588150895993835487232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-711460388189662923958306167953281265546459508373262116283975513178035746677452332505293686909936285701526855988917308240530554296889473438692461346535624381 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 26441454024024860773862794139939874475320100207395335614665196290398250958930611115313800267692755243143292938529419943930720326271244969139176320398597816320) * (2521653559114919736276893056863772819072732945193799554316062573470902534382878409892444636124873661341027540066663736718246491076588150895993835487232000000000000000000000 : Int) = (1680026904913767788529900332907439844853253837448070902912540341573165531361168460569871881878073451562578033788469667917626721066333949691291627004143679506061397612785619 : Int) * 26441454024024860773862794139939874475320100207395335614665196290398250958930611115313800267692755243143292938529419943930720326271244969139176320398597816320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogK : Rat) * L2.lo)) = N3.frac (1680026904913767788529900332907439844853253837448070902912540341573165531361168460569871881878073451562578033788469667917626721066333949691291627004143679506061397612785619) (2521653559114919736276893056863772819072732945193799554316062573470902534382878409892444636124873661341027540066663736718246491076588150895993835487232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32646031575807395977324276914471633104138152931743019282843265983326249528897117756886164217530926120860206151094920778838024328720488 : Int) * 1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 + (1363553030263149704753488622974755532854170749657441330873100234601984534498025141732386225231162144654124714236345522355515078734849 : Int) * 1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385) * (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 : Int) = (-2134381164568988771874768513026514850171855641371259125743312580751644921485960956490074842431014074338990005481976496885679709172102422308618277380946039753 : Int) * 1213291080301801430889452164934070366386080047559744162011121412431155613534153574969704000241734958656015926393851504909354436478970385 * 1442261128583174224028879680360356789562914556767018306254465252203540961396215151744389105510513922353270523919786542396221108705704271043955072021741699072 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) = N3.frac (-2134381164568988771874768513026514850171855641371259125743312580751644921485960956490074842431014074338990005481976496885679709172102422308618277380946039753) (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1070321530878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2134381164568988771874768513026514850171855641371259125743312580751644921485960956490074842431014074338990005481976496885679709172102422308618277380946039753 : Int) * 1070321530878 + (1 : Int) * 79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960) * (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 : Int) = (-2134381164494876124615394334103048876984325256023121148656632036297035967819441614813758332798496913495062855377407600636552805292051780542933837269621183433 : Int) * 79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 * 1070321530878 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogUp - q11EdgeS003G017082P06LogDown) / q11EdgeS003G017082P06LogDown)) = N3.frac (-2134381164494876124615394334103048876984325256023121148656632036297035967819441614813758332798496913495062855377407600636552805292051780542933837269621183433) (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7564960677344759208830679170591318457218198835581398662948187720412707603148635229677333908374620984023082620199991210154739473229764452687981506461696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2134381164494876124615394334103048876984325256023121148656632036297035967819441614813758332798496913495062855377407600636552805292051780542933837269621183433 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960) * (7564960677344759208830679170591318457218198835581398662948187720412707603148635229677333908374620984023082620199991210154739473229764452687981506461696000000000000000000000 : Int) = (5040080714748371298418494384402410391300392773360723178519616302492329205077549778260110553090437527020064720547273035526873534820534756522160528190012770754800091825287303 : Int) * 79324362072074582321588382419819623425960300622186006843995588871194752876791833345941400803078265729429878815588259831792160978813734907417528961195793448960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogUp - q11EdgeS003G017082P06LogDown) / q11EdgeS003G017082P06LogDown)) + ((q11EdgeS003G017082P06LogK : Rat) * L2.hi)) = N3.frac (5040080714748371298418494384402410391300392773360723178519616302492329205077549778260110553090437527020064720547273035526873534820534756522160528190012770754800091825287303) (7564960677344759208830679170591318457218198835581398662948187720412707603148635229677333908374620984023082620199991210154739473229764452687981506461696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2521653559114919736276893056863772819072732945193799554316062573470902534382878409892444636124873661341027540066663736718246491076588150895993835487232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (732538817734 : Int) * 2521653559114919736276893056863772819072732945193799554316062573470902534382878409892444636124873661341027540066663736718246491076588150895993835487232000000000000000000000 ≤ (1680026904913767788529900332907439844853253837448070902912540341573165531361168460569871881878073451562578033788469667917626721066333949691291627004143679506061397612785619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435411027208146344362107777097944834069201306364695790037822601236275364046661581568157621588649468613643390796990723560486594098832454476432218519330947831476496413753344 rfl
  have hInt115 : (1680026904913767788529900332907439844853253837448070902912540341573165531361168460569871881878073451562578033788469667917626721066333949691291627004143679506061397612785619 : Int) * 1099511627776 < ((732538817734 : Int)+1) * 2521653559114919736276893056863772819072732945193799554316062573470902534382878409892444636124873661341027540066663736718246491076588150895993835487232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086242531906773391914785279765827985003531638829103764278239972234627170336216828324287014536224192727384149269673013157759896977755696419561616967901052168523503586246655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogK : Rat) * L2.lo))) = N3.frac (732538817734) 1099511627776 := root129_rdn_cert (732538817734 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7564960677344759208830679170591318457218198835581398662948187720412707603148635229677333908374620984023082620199991210154739473229764452687981506461696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((732538817736 : Int)-1) * 7564960677344759208830679170591318457218198835581398662948187720412707603148635229677333908374620984023082620199991210154739473229764452687981506461696000000000000000000000 < (5040080714748371298418494384402410391300392773360723178519616302492329205077549778260110553090437527020064720547273035526873534820534756522160528190012770754800091825287303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512546733877723635354510851168415683044364124860776428317736147734066381837644590610961558876076950275138505920617935952851989881239379581825695859617128295913520394928127 rfl
  have hInt119 : (5040080714748371298418494384402410391300392773360723178519616302492329205077549778260110553090437527020064720547273035526873534820534756522160528190012770754800091825287303 : Int) * 1099511627776 ≤ (732538817736 : Int) * 7564960677344759208830679170591318457218198835581398662948187720412707603148635229677333908374620984023082620199991210154739473229764452687981506461696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6052413943467035573476168319422902774173834710720622234630451572678641221310990639066372349498544033747944114279373274201887483348525073106155810602078871704086479605071872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogUp - q11EdgeS003G017082P06LogDown) / q11EdgeS003G017082P06LogDown)) + ((q11EdgeS003G017082P06LogK : Rat) * L2.hi))) = N3.frac (732538817736) 1099511627776 := root129_rup_cert (732538817736 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082P06LogPositive.lo = N3.frac (366269408867) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G017082P06LogPositive.hi = N3.frac (91567352217) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (732538817734 : Int) * 549755813888 = (366269408867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogK : Rat) * L2.lo))) = q11EdgeS003G017082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (732538817736 : Int) * 137438953472 = (91567352217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082P06LogY * q11EdgeS003G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P06LogY) * q11EdgeS003G017082P06LogP6) / ((1 : Rat) - (q11EdgeS003G017082P06LogY ^ 2))))) + ((q11EdgeS003G017082P06LogUp - q11EdgeS003G017082P06LogDown) / q11EdgeS003G017082P06LogDown)) + ((q11EdgeS003G017082P06LogK : Rat) * L2.hi))) = q11EdgeS003G017082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082P06LogValue : QI := ⟨((366269408867 : Rat) / 549755813888), ((91567352217 : Rat) / 137438953472)⟩
theorem q11EdgeS003G017082P06LogValue_exact : logI q11EdgeS003G017082P06LogArgument = q11EdgeS003G017082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P06LogArgument q11EdgeS003G017082P06LogK q11EdgeS003G017082P06LogPositive q11EdgeS003G017082P06LogValue q11EdgeS003G017082P06LogK_exact q11EdgeS003G017082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P06LogArgument = N3.frac (50280882912946214154937522170923901949288881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (50280882912946214154937522170923901949288881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50280882912946214154937522170923901949288880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P06LogPositive.lo = N3.frac (366269408867) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G017082P06LogPositive.hi = N3.frac (91567352217) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G017082P06LogValue.lo = N3.frac (366269408867) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G017082P06LogValue.hi = N3.frac (91567352217) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (366269408867 : Int) * 549755813888 = (366269408867 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G017082P06LogPositive.lo = q11EdgeS003G017082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91567352217 : Int) * 137438953472 = (91567352217 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G017082P06LogPositive.hi = q11EdgeS003G017082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P06AtanMagnitude : Rat := ((2312585555213432717203 : Rat) / 488582457650000000000)
def q11EdgeS003G017082P06AtanReduced : Rat := ((488582457650000000000 : Rat) / 2312585555213432717203)
def q11EdgeS003G017082P06AtanRatio : Rat := ((-358255724613432717203 : Rat) / 9738924678503730868812)
def q11EdgeS003G017082P06AtanDown : Rat := ((-40446594253 : Rat) / 1099511627776)
def q11EdgeS003G017082P06AtanUp : Rat := ((-10111648563 : Rat) / 274877906944)
def q11EdgeS003G017082P06AtanIndex : Nat := 1
theorem q11EdgeS003G017082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P06AtanArgument = q11EdgeS003G017082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P06AtanArgument = N3.frac (2312585555213432717203) (488582457650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt5 : (0 : Int) * 488582457650000000000 ≤ (2312585555213432717203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2312585555213432717203 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P06AtanMagnitude = N3.frac (2312585555213432717203) (488582457650000000000) := rfl
  have hInt8 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2312585555213432717203 : Int) * 488582457650000000000 = (2312585555213432717203 : Int) * 488582457650000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P06AtanArgument = q11EdgeS003G017082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P06AtanMagnitude = q11EdgeS003G017082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P06AtanMagnitude = N3.frac (2312585555213432717203) (488582457650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt5 : (1 : Int) * 488582457650000000000 < (2312585555213432717203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1824003097563432717202 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 488582457650000000000 * (2312585555213432717203 : Int) = (488582457650000000000 : Int) * 1 * (2312585555213432717203 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P06AtanMagnitude) = N3.frac (488582457650000000000) (2312585555213432717203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P06AtanReduced = N3.frac (488582457650000000000) (2312585555213432717203) := rfl
  have hInt14 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (488582457650000000000 : Int) * 2312585555213432717203 = (488582457650000000000 : Int) * 2312585555213432717203 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P06AtanMagnitude) = q11EdgeS003G017082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P06AtanIndex_exact : atIdx q11EdgeS003G017082P06AtanReduced = q11EdgeS003G017082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P06AtanReduced = N3.frac (488582457650000000000) (2312585555213432717203) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2312585555213432717203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2312585555213432717202 rfl
  have hInt12 : (1 : Int) * 2312585555213432717203 ≤ (488582457650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1596074105986567282797 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2312585555213432717203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2312585555213432717202 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (488582457650000000000 : Int) * 8 < (3 : Int) * 2312585555213432717203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3029097004440298151608 rfl
  have hBridge25 : q11EdgeS003G017082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P06AtanIndex]
theorem q11EdgeS003G017082P06AtanRatio_exact : (q11EdgeS003G017082P06AtanReduced - (q11EdgeS003G017082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P06AtanReduced * ((q11EdgeS003G017082P06AtanIndex : Rat) / 4)) = q11EdgeS003G017082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P06AtanReduced = N3.frac (488582457650000000000) (2312585555213432717203) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9250342220853730868812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((488582457650000000000 : Int) * 4 - (1 : Int) * 2312585555213432717203) * (9250342220853730868812 : Int) = (-358255724613432717203 : Int) * 2312585555213432717203 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P06AtanReduced - ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-358255724613432717203) (9250342220853730868812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (488582457650000000000 : Int) * (1 : Int) * (2312585555213432717203 : Int) = (122145614412500000000 : Int) * 2312585555213432717203 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P06AtanReduced * ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (122145614412500000000) (2312585555213432717203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2312585555213432717203 + (122145614412500000000 : Int) * 1) * (2312585555213432717203 : Int) = (2434731169625932717203 : Int) * 1 * 2312585555213432717203 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P06AtanReduced * ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2434731169625932717203) (2312585555213432717203) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9250342220853730868812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2312585555213432717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9738924678503730868812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2434731169625932717203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-358255724613432717203 : Int) * 2312585555213432717203 * (9738924678503730868812 : Int) = (-358255724613432717203 : Int) * 9250342220853730868812 * (2434731169625932717203 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P06AtanReduced - ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P06AtanReduced * ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-358255724613432717203) (9738924678503730868812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P06AtanRatio = N3.frac (-358255724613432717203) (9738924678503730868812) := rfl
  have hInt35 : (9738924678503730868812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9738924678503730868812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-358255724613432717203 : Int) * 9738924678503730868812 = (-358255724613432717203 : Int) * 9738924678503730868812 := rfl
  have hBridge38 : ((q11EdgeS003G017082P06AtanReduced - ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P06AtanReduced * ((q11EdgeS003G017082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P06AtanDown_exact : rdn q11EdgeS003G017082P06AtanRatio = q11EdgeS003G017082P06AtanDown := by
  have hBridge1 : q11EdgeS003G017082P06AtanRatio = N3.frac (-358255724613432717203) (9738924678503730868812) := rfl
  have hInt2 : 0 < (9738924678503730868812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-40446594253 : Int) * 9738924678503730868812 ≤ (-358255724613432717203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2183078350624928306908 rfl
  have hInt4 : (-358255724613432717203 : Int) * 1099511627776 < ((-40446594253 : Int)+1) * 9738924678503730868812 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7555846327878802561903 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P06AtanRatio) = N3.frac (-40446594253) 1099511627776 := root129_rdn_cert (-40446594253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-40446594253 : Int) * 1099511627776 = (-40446594253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P06AtanRatio) = q11EdgeS003G017082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P06AtanUp_exact : rup q11EdgeS003G017082P06AtanRatio = q11EdgeS003G017082P06AtanUp := by
  have hBridge1 : q11EdgeS003G017082P06AtanRatio = N3.frac (-358255724613432717203) (9738924678503730868812) := rfl
  have hInt2 : 0 < (9738924678503730868812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-40446594252 : Int)-1) * 9738924678503730868812 < (-358255724613432717203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183078350624928306907 rfl
  have hInt4 : (-358255724613432717203 : Int) * 1099511627776 ≤ (-40446594252 : Int) * 9738924678503730868812 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7555846327878802561904 rfl
  have hBridge5 : (rup q11EdgeS003G017082P06AtanRatio) = N3.frac (-40446594252) 1099511627776 := root129_rup_cert (-40446594252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P06AtanUp = N3.frac (-10111648563) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-40446594252 : Int) * 274877906944 = (-10111648563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P06AtanRatio) = q11EdgeS003G017082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P06AtanH0 : Rat := ((8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G017082P06AtanH1 : Rat := ((2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G017082P06AtanH2 : Rat := ((1223242759704944993918038104807794342136525734876169312836257235184227835613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G017082P06AtanH3 : Rat := ((144536546693221736543662540057882274994194891875759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G017082P06AtanH4 : Rat := ((13283460672880919608115855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G017082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P06AtanP1 : Rat := ((1635926986666812628009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G017082P06AtanP2 : Rat := ((2676257105704757741975644182620269011304081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G017082P06AtanP3 : Rat := ((4378161222481229772573130889063878295255599462968084379836604729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G017082P06AtanP4 : Rat := ((7162352095835206854028832436253433579306130253009718007974213367397626163360247254561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G017082P06AtanP5 : Rat := ((11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G017082P06AtanP6 : Rat := ((19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G017082P06AtanH6_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 6 0 = q11EdgeS003G017082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P06AtanH5_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 5 1 = q11EdgeS003G017082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1635926986666812628009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH6)) = q11EdgeS003G017082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P06AtanDown ^ 2) 5 0 q11EdgeS003G017082P06AtanH6 q11EdgeS003G017082P06AtanH5 q11EdgeS003G017082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f2bdf6f8fa2ca2fd : q11EdgeS003G017082P06AtanH4 = N3.frac (13283460672880919608115855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanH4_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 4 2 = q11EdgeS003G017082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH4 = N3.frac (13283460672880919608115855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2bdf6f8fa2ca2fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1635926986666812628009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1635926986666812628009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH5) = N3.frac (-1635926986666812628009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1635926986666812628009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283460672880919608115855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH5)) = N3.frac (13283460672880919608115855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283460672880919608115855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283460672880919608115855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH5)) = q11EdgeS003G017082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P06AtanDown ^ 2) 4 1 q11EdgeS003G017082P06AtanH5 q11EdgeS003G017082P06AtanH4 q11EdgeS003G017082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91ba50c57fce1731 : q11EdgeS003G017082P06AtanH3 = N3.frac (144536546693221736543662540057882274994194891875759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanH3_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 3 3 = q11EdgeS003G017082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH3 = N3.frac (144536546693221736543662540057882274994194891875759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ba50c57fce1731
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P06AtanH4 = N3.frac (13283460672880919608115855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2bdf6f8fa2ca2fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1635926986666812628009 : Int) * (13283460672880919608115855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21730771791093194071751197289963421677489982695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH4) = N3.frac (-21730771791093194071751197289963421677489982695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21730771791093194071751197289963421677489982695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144536546693221736543662540057882274994194891875759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH4)) = N3.frac (144536546693221736543662540057882274994194891875759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144536546693221736543662540057882274994194891875759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144536546693221736543662540057882274994194891875759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH4)) = q11EdgeS003G017082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P06AtanDown ^ 2) 3 2 q11EdgeS003G017082P06AtanH4 q11EdgeS003G017082P06AtanH3 q11EdgeS003G017082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ebb101994f59479d : q11EdgeS003G017082P06AtanH2 = N3.frac (1223242759704944993918038104807794342136525734876169312836257235184227835613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanH2_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 2 4 = q11EdgeS003G017082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH2 = N3.frac (1223242759704944993918038104807794342136525734876169312836257235184227835613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebb101994f59479d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P06AtanH3 = N3.frac (144536546693221736543662540057882274994194891875759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ba50c57fce1731
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1635926986666812628009 : Int) * (144536546693221736543662540057882274994194891875759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-236451237295069296637412641409637866384121131726925028403172462311533831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH3) = N3.frac (-236451237295069296637412641409637866384121131726925028403172462311533831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-236451237295069296637412641409637866384121131726925028403172462311533831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223242759704944993918038104807794342136525734876169312836257235184227835613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH3)) = N3.frac (1223242759704944993918038104807794342136525734876169312836257235184227835613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223242759704944993918038104807794342136525734876169312836257235184227835613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223242759704944993918038104807794342136525734876169312836257235184227835613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH3)) = q11EdgeS003G017082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P06AtanDown ^ 2) 2 3 q11EdgeS003G017082P06AtanH3 q11EdgeS003G017082P06AtanH2 q11EdgeS003G017082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a8bc766781070b0 : q11EdgeS003G017082P06AtanH1 = N3.frac (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanH1_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 1 5 = q11EdgeS003G017082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH1 = N3.frac (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a8bc766781070b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P06AtanH2 = N3.frac (1223242759704944993918038104807794342136525734876169312836257235184227835613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebb101994f59479d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1635926986666812628009 : Int) * (1223242759704944993918038104807794342136525734876169312836257235184227835613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2001135841846106632487960468658642617655546469074264756315547855954811342344413894750514571484517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH2) = N3.frac (-2001135841846106632487960468658642617655546469074264756315547855954811342344413894750514571484517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2001135841846106632487960468658642617655546469074264756315547855954811342344413894750514571484517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH2)) = N3.frac (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH2)) = q11EdgeS003G017082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P06AtanDown ^ 2) 1 4 q11EdgeS003G017082P06AtanH2 q11EdgeS003G017082P06AtanH1 q11EdgeS003G017082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87e649a6fa50cdbb : q11EdgeS003G017082P06AtanH0 = N3.frac (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanH0_exact : hsum (-q11EdgeS003G017082P06AtanDown ^ 2) 0 6 = q11EdgeS003G017082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge8 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (-1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P06AtanH0 = N3.frac (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87e649a6fa50cdbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P06AtanH1 = N3.frac (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a8bc766781070b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1635926986666812628009 : Int) * (2465063890646805038533762110157174049748468176852859684532517509178708971934295421381770695840260763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4032664542566997088350437570674586154229960182833407079627552536933007392739892207539974243796435095247719201843877510867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH1) = N3.frac (-4032664542566997088350437570674586154229960182833407079627552536933007392739892207539974243796435095247719201843877510867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4032664542566997088350437570674586154229960182833407079627552536933007392739892207539974243796435095247719201843877510867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH1)) = N3.frac (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P06AtanDown ^ 2)) * q11EdgeS003G017082P06AtanH1)) = q11EdgeS003G017082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P06AtanDown ^ 2) 0 5 q11EdgeS003G017082P06AtanH1 q11EdgeS003G017082P06AtanH0 q11EdgeS003G017082P06AtanH1_exact hBridge33
theorem q11EdgeS003G017082P06AtanP0_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ace6faa694570682 : q11EdgeS003G017082P06AtanP1 = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanP1_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP1 = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace6faa694570682
  have hBridge2 : q11EdgeS003G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge10 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1635926986666812628009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06AtanP0 * (q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1635926986666812628009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1635926986666812628009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P06AtanP0 * (q11EdgeS003G017082P06AtanDown ^ 2)) = q11EdgeS003G017082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06AtanDown ^ 2) 0 q11EdgeS003G017082P06AtanP0 q11EdgeS003G017082P06AtanP1 q11EdgeS003G017082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c093f089eabcc223 : q11EdgeS003G017082P06AtanP2 = N3.frac (2676257105704757741975644182620269011304081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanP2_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP2 = N3.frac (2676257105704757741975644182620269011304081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c093f089eabcc223
  have hBridge2 : q11EdgeS003G017082P06AtanP1 = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace6faa694570682
  have hBridge3 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge10 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1635926986666812628009 : Int) * (1635926986666812628009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2676257105704757741975644182620269011304081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06AtanP1 * (q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (2676257105704757741975644182620269011304081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2676257105704757741975644182620269011304081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2676257105704757741975644182620269011304081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P06AtanP1 * (q11EdgeS003G017082P06AtanDown ^ 2)) = q11EdgeS003G017082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06AtanDown ^ 2) 1 q11EdgeS003G017082P06AtanP1 q11EdgeS003G017082P06AtanP2 q11EdgeS003G017082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b382a3e2c4147c8 : q11EdgeS003G017082P06AtanP3 = N3.frac (4378161222481229772573130889063878295255599462968084379836604729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanP3_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP3 = N3.frac (4378161222481229772573130889063878295255599462968084379836604729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b382a3e2c4147c8
  have hBridge2 : q11EdgeS003G017082P06AtanP2 = N3.frac (2676257105704757741975644182620269011304081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c093f089eabcc223
  have hBridge3 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge10 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2676257105704757741975644182620269011304081 : Int) * (1635926986666812628009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4378161222481229772573130889063878295255599462968084379836604729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06AtanP2 * (q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (4378161222481229772573130889063878295255599462968084379836604729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4378161222481229772573130889063878295255599462968084379836604729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4378161222481229772573130889063878295255599462968084379836604729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P06AtanP2 * (q11EdgeS003G017082P06AtanDown ^ 2)) = q11EdgeS003G017082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06AtanDown ^ 2) 2 q11EdgeS003G017082P06AtanP2 q11EdgeS003G017082P06AtanP3 q11EdgeS003G017082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f44ee15037e2a60 : q11EdgeS003G017082P06AtanP4 = N3.frac (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanP4_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP4 = N3.frac (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f44ee15037e2a60
  have hBridge2 : q11EdgeS003G017082P06AtanP3 = N3.frac (4378161222481229772573130889063878295255599462968084379836604729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b382a3e2c4147c8
  have hBridge3 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge10 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4378161222481229772573130889063878295255599462968084379836604729 : Int) * (1635926986666812628009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06AtanP3 * (q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P06AtanP3 * (q11EdgeS003G017082P06AtanDown ^ 2)) = q11EdgeS003G017082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06AtanDown ^ 2) 3 q11EdgeS003G017082P06AtanP3 q11EdgeS003G017082P06AtanP4 q11EdgeS003G017082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9dcc9b3fa0a6ff8 : q11EdgeS003G017082P06AtanP5 = N3.frac (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanP5_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP5 = N3.frac (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9dcc9b3fa0a6ff8
  have hBridge2 : q11EdgeS003G017082P06AtanP4 = N3.frac (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f44ee15037e2a60
  have hBridge3 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge10 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7162352095835206854028832436253433579306130253009718007974213367397626163360247254561 : Int) * (1635926986666812628009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06AtanP4 * (q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P06AtanP4 * (q11EdgeS003G017082P06AtanDown ^ 2)) = q11EdgeS003G017082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06AtanDown ^ 2) 4 q11EdgeS003G017082P06AtanP4 q11EdgeS003G017082P06AtanP5 q11EdgeS003G017082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b248cf9dc103e802 : q11EdgeS003G017082P06AtanP6 = N3.frac (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanP6_exact : (q11EdgeS003G017082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P06AtanP6 = N3.frac (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b248cf9dc103e802
  have hBridge2 : q11EdgeS003G017082P06AtanP5 = N3.frac (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9dcc9b3fa0a6ff8
  have hBridge3 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40446594253 : Int) * (-40446594253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1635926986666812628009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P06AtanDown ^ 2) = (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanDown) := pow_two q11EdgeS003G017082P06AtanDown
  have hBridge10 : (q11EdgeS003G017082P06AtanDown ^ 2) = N3.frac (1635926986666812628009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11717085081586419925147573110660211733821523647096453442228648986561006866799581466627133901159847621599049 : Int) * (1635926986666812628009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P06AtanP5 * (q11EdgeS003G017082P06AtanDown ^ 2)) = N3.frac (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P06AtanP5 * (q11EdgeS003G017082P06AtanDown ^ 2)) = q11EdgeS003G017082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P06AtanDown ^ 2) 5 q11EdgeS003G017082P06AtanP5 q11EdgeS003G017082P06AtanP6 q11EdgeS003G017082P06AtanP5_exact hBridge19
def q11EdgeS003G017082P06AtanSeries : QI := ⟨((-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009 : Rat) / (3465 * 2 ^ 520)), ((-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G017082P06AtanShifted : QI := ⟨((236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223 : Rat) / (330448150634765625 * 2 ^ 520)), ((236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G017082P06AtanPositive : QI := ⟨((1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279 : Rat) / (330448150634765625 * 2 ^ 520)), ((1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G017082P06AtanValue : QI := ⟨((749090151179 : Rat) / 549755813888), ((187272537795 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5eb58ef0090d7a8c : q11EdgeS003G017082P06AtanSeries.lo = N3.frac (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22647035e98f70af : q11EdgeS003G017082P06AtanSeries.hi = N3.frac (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanSeries_exact : atser q11EdgeS003G017082P06AtanRatio = q11EdgeS003G017082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P06AtanRatio q11EdgeS003G017082P06AtanDown q11EdgeS003G017082P06AtanUp q11EdgeS003G017082P06AtanH0 q11EdgeS003G017082P06AtanP6 q11EdgeS003G017082P06AtanSeries
    q11EdgeS003G017082P06AtanDown_exact q11EdgeS003G017082P06AtanUp_exact q11EdgeS003G017082P06AtanH0_exact q11EdgeS003G017082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P06AtanDown = N3.frac (-40446594253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P06AtanUp = N3.frac (-10111648563) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G017082P06AtanH0 = N3.frac (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87e649a6fa50cdbb
  have hBridge7 : q11EdgeS003G017082P06AtanP6 = N3.frac (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b248cf9dc103e802
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-40446594253 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40446594252 rfl
  have hBridge11 : q11EdgeS003G017082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-40446594253 : Int) * (8943463163028571266069409493419761558398200611970426064878607117876411002895614847184181174871881150830156771683726187036973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-361732625771668612645003911915655369164538984757664117881680475796544938833983741837021175540083816166466045060672032730235235240316169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanH0) = N3.frac (-361732625771668612645003911915655369164538984757664117881680475796544938833983741837021175540083816166466045060672032730235235240316169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P06AtanDown) = N3.frac (40446594253) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-40446594253) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (40446594253 : Int) * (19168295690038336342534703729270498944900278201184137302723363261552702157327082286816510677605781109761735176784764054585163441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (775292278296509244061645187309369830507246155950115505623093705743548858933166268263210778438363122033664960200650576828145249931816304573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) = N3.frac (775292278296509244061645187309369830507246155950115505623093705743548858933166268263210778438363122033664960200650576828145249931816304573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (775292278296509244061645187309369830507246155950115505623093705743548858933166268263210778438363122033664960200650576828145249931816304573 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59637867561269941850895783639182294654403550457701192740237977364888373764089712943323906033720240156435766169280813602165019225524331121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) / (13 : Rat)) = N3.frac (59637867561269941850895783639182294654403550457701192740237977364888373764089712943323906033720240156435766169280813602165019225524331121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-361732625771668612645003911915655369164538984757664117881680475796544938833983741837021175540083816166466045060672032730235235240316169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (59637867561269941850895783639182294654403550457701192740237977364888373764089712943323906033720240156435766169280813602165019225524331121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanH0) - (((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) / (13 : Rat))) = N3.frac (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-361732625771668612645003911915655369164538984757664117881680475796544938833983741837021175540083816166466045060672032730235235240316169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (59637867561269941850895783639182294654403550457701192740237977364888373764089712943323906033720240156435766169280813602165019225524331121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-437307911092366409574148590099695741386320047315036471527053981005997251385225108049180043168312610057284054933180310456602465247649448142523435315938109625479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanH0) + (((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) / (13 : Rat))) = N3.frac (-437307911092366409574148590099695741386320047315036471527053981005997251385225108049180043168312610057284054933180310456602465247649448142523435315938109625479) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10111648563 : Int) * 1099511627776 - (-40446594253 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G017082P06AtanUp - q11EdgeS003G017082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-437307911092366409574148590099695741386320047315036471527053981005997251385225108049180043168312610057284054933180310456602465247649448142523435315938109625479 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanH0) + (((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P06AtanUp - q11EdgeS003G017082P06AtanDown)) = N3.frac (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P06AtanSeries.lo = N3.frac (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eb58ef0090d7a8c
  have hBridge53 : q11EdgeS003G017082P06AtanSeries.hi = N3.frac (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22647035e98f70af
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanH0) - (((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) / (13 : Rat))) = q11EdgeS003G017082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P06AtanDown * q11EdgeS003G017082P06AtanH0) + (((-q11EdgeS003G017082P06AtanDown) * q11EdgeS003G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P06AtanUp - q11EdgeS003G017082P06AtanDown)) = q11EdgeS003G017082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_57b9863419cd20f0 : q11EdgeS003G017082P06AtanShifted.lo = N3.frac (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24089317ecf3bb6e : q11EdgeS003G017082P06AtanShifted.hi = N3.frac (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanShifted_exact : atanS q11EdgeS003G017082P06AtanReduced = q11EdgeS003G017082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P06AtanReduced q11EdgeS003G017082P06AtanRatio q11EdgeS003G017082P06AtanIndex q11EdgeS003G017082P06AtanSeries q11EdgeS003G017082P06AtanShifted
    q11EdgeS003G017082P06AtanIndex_exact q11EdgeS003G017082P06AtanRatio_exact q11EdgeS003G017082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P06AtanSeries.lo = N3.frac (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eb58ef0090d7a8c
  have hBridge9 : q11EdgeS003G017082P06AtanSeries.hi = N3.frac (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22647035e98f70af
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-437307911092366409987439012299296438413027827934569773482070585677866517075074291187856473353454320754518723746861574740702324800765486405527018548821724294009 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P06AtanSeries.lo) = N3.frac (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-437307911081549550847303677017958506985086726065617578962719855968270272520123194974169555294595749410169055253111510140266791299316720906794701407351814165639 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P06AtanSeries.hi) = N3.frac (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P06AtanShifted.lo = N3.frac (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b9863419cd20f0
  have hBridge21 : q11EdgeS003G017082P06AtanShifted.hi = N3.frac (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24089317ecf3bb6e
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P06AtanSeries.lo) = q11EdgeS003G017082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P06AtanSeries.hi) = q11EdgeS003G017082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3dbb6a6918ba29e9 : q11EdgeS003G017082P06AtanPositive.lo = N3.frac (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2a2090a2c0479cb : q11EdgeS003G017082P06AtanPositive.hi = N3.frac (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P06AtanPositive_exact : atanP q11EdgeS003G017082P06AtanMagnitude = q11EdgeS003G017082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P06AtanMagnitude q11EdgeS003G017082P06AtanReduced q11EdgeS003G017082P06AtanShifted q11EdgeS003G017082P06AtanPositive
    q11EdgeS003G017082P06AtanReduced_exact q11EdgeS003G017082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P06AtanMagnitude = N3.frac (2312585555213432717203) (488582457650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt7 : (1 : Int) * 488582457650000000000 < (2312585555213432717203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1824003097563432717202 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P06AtanShifted.lo = N3.frac (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b9863419cd20f0
  have hBridge24 : q11EdgeS003G017082P06AtanShifted.hi = N3.frac (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24089317ecf3bb6e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (236157178946525805392733811380405672743014674809434464424572276688840045907507701142920348483938856654632209995647022581428729243190808192048310021249122909596590913688320041 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P06AtanShifted.hi) = N3.frac (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (236157178945494229315852225384379586499351517523956900374165885256593570897732261680281033337556386565200987304240581404686951325288791869737772222378184770712945950611851223 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P06AtanShifted.lo) = N3.frac (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P06AtanPositive.lo = N3.frac (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dbb6a6918ba29e9
  have hBridge46 : q11EdgeS003G017082P06AtanPositive.hi = N3.frac (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a2090a2c0479cb
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P06AtanShifted.hi) = q11EdgeS003G017082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P06AtanShifted.lo) = q11EdgeS003G017082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P06AtanValue_exact : atanI q11EdgeS003G017082P06AtanArgument = q11EdgeS003G017082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P06AtanArgument q11EdgeS003G017082P06AtanMagnitude q11EdgeS003G017082P06AtanPositive q11EdgeS003G017082P06AtanValue
    q11EdgeS003G017082P06AtanMagnitude_exact q11EdgeS003G017082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P06AtanArgument = N3.frac (2312585555213432717203) (488582457650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt7 : (0 : Int) * 488582457650000000000 ≤ (2312585555213432717203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2312585555213432717203 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P06AtanPositive.lo = N3.frac (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dbb6a6918ba29e9
  have hBridge10 : q11EdgeS003G017082P06AtanPositive.hi = N3.frac (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a2090a2c0479cb
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1498180302358 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 484540123143538923954320293598003146092949256622126845739813596279683729211714852536295628177221926740155370412289659888832402100747192289135933640637299451765938243453845504 rfl
  have hInt13 : (1545486896319666266143648390763086516251557080108406040028334056132130504414392425980818570569898631921266007388803215450127364253711660685421210900182795870671479834938296279 : Int) * 1099511627776 < ((1498180302358 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 649689722492474234005249936352759960150117212331795103816146862765626631242504880730757458813703863712626865637909904715861377292402096403842401169081484548234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P06AtanPositive.lo) = N3.frac (1498180302358) 1099511627776 := root129_rdn_cert (1498180302358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1498180302360 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 484540175209873025722788603351285843497603618651236260133851345148319548189802139852766135350642482653609727422425627958936640764545040943633986224040750308716702187957256191 rfl
  have hInt17 : (1545486896320697842226201125987292668285018088543637419609955779909146589171947667738684437518552200677032495515164285579133053351864674830755217596019480453020016472063359017 : Int) * 1099511627776 ≤ (1498180302360 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 649689670426140132236781626599477262745462850302685689422109113896990812264417593414286951640283307799172508627773936645757138628604247749344348585678033691283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G017082P06AtanPositive.hi) = N3.frac (1498180302360) 1099511627776 := root129_rup_cert (1498180302360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P06AtanValue.lo = N3.frac (749090151179) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G017082P06AtanValue.hi = N3.frac (187272537795) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1498180302358 : Int) * 549755813888 = (749090151179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P06AtanPositive.lo) = q11EdgeS003G017082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1498180302360 : Int) * 137438953472 = (187272537795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P06AtanPositive.hi) = q11EdgeS003G017082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P06 : EV := ⟨⟨((-142224438617 : Rat) / 274877906944), ((-568897754465 : Rat) / 1099511627776)⟩, ⟨((366269408867 : Rat) / 1099511627776), ((91567352217 : Rat) / 274877906944)⟩, ⟨((749090151179 : Rat) / 549755813888), ((187272537795 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G017082P06AtU_exact : edge q11EdgeS003G017082P06U q11EdgeS003G017082Y = q11EdgeS003G017082P06 := by
  refine q11Edge082_exact q11EdgeS003G017082P06U q11EdgeS003G017082Y q11EdgeS003G017082P06LogArgument q11EdgeS003G017082P06AtanArgument q11EdgeS003G017082P06LogValue q11EdgeS003G017082P06AtanValue q11EdgeS003G017082P06
    q11EdgeS003G017082P06LogArgument_exact q11EdgeS003G017082P06AtanArgument_exact q11EdgeS003G017082P06LogValue_exact q11EdgeS003G017082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P06U = N3.frac (6937756665640298151609) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (6937756665640298151609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6937756665640298151609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P06LogValue.lo = N3.frac (366269408867) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G017082P06LogValue.hi = N3.frac (91567352217) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (366269408867 : Int) * (1099511627776 : Int) = (366269408867 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) = N3.frac (366269408867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (91567352217 : Int) * (274877906944 : Int) = (91567352217 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) = N3.frac (91567352217) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P06AtanValue.lo = N3.frac (749090151179) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G017082P06AtanValue.hi = N3.frac (187272537795) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((366269408867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-733242218909 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) - (1 : Rat)) = N3.frac (-733242218909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6937756665640298151609 : Int) * (-733242218909 : Int) * (5587648246660276134604785582080000 : Int) = (-5087056091764797415934114448574581 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5087056091764797415934114448574581) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (749090151179 : Int) * (4365350192703340730159988736 : Int) = (1715588939364589992512578125 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.lo) = N3.frac (1715588939364589992512578125) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5087056091764797415934114448574581 : Int) * 4365350192703340730159988736 + (1715588939364589992512578125 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-2891102249378122225518014448574581 : Int) * 5587648246660276134604785582080000 * 4365350192703340730159988736 := rfl
  have hBridge57 : ((q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.lo)) = N3.frac (-2891102249378122225518014448574581) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((91567352217 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-183310554727 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) - (1 : Rat)) = N3.frac (-183310554727) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6937756665640298151609 : Int) * (-183310554727 : Int) * (1396912061665069033651196395520000 : Int) = (-1271764022939464914817118537605743 : Int) * 5081936475708313205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1271764022939464914817118537605743) (1396912061665069033651196395520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1091337548175835182539997184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (187272537795 : Int) * (1091337548175835182539997184 : Int) = (428897234841720055695703125 : Int) * 1016387295141662641 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.hi) = N3.frac (428897234841720055695703125) (1091337548175835182539997184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1091337548175835182539997184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1271764022939464914817118537605743 : Int) * 1091337548175835182539997184 + (428897234841720055695703125 : Int) * 1396912061665069033651196395520000) * (1396912061665069033651196395520000 : Int) = (-722775562342063243526618537605743 : Int) * 1396912061665069033651196395520000 * 1091337548175835182539997184 := rfl
  have hBridge77 : ((q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.hi)) = N3.frac (-722775562342063243526618537605743) (1396912061665069033651196395520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-568897754468 : Int) * 5587648246660276134604785582080000 ≤ (-2891102249378122225518014448574581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1494221531877595128209702486278144 rfl
  have hInt80 : (-2891102249378122225518014448574581 : Int) * 1099511627776 < ((-568897754468 : Int)+1) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4093426714782681006395083095801855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.lo))) = N3.frac (-568897754468) 1099511627776 := root129_rdn_cert (-568897754468 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1396912061665069033651196395520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-568897754465 : Int)-1) * 1396912061665069033651196395520000 < (-722775562342063243526618537605743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292570430747575437774026736402431 rfl
  have hInt84 : (-722775562342063243526618537605743 : Int) * 1099511627776 ≤ (-568897754465 : Int) * 1396912061665069033651196395520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1104341630917493595877169659117568 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.hi))) = N3.frac (-568897754465) 1099511627776 := root129_rup_cert (-568897754465 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P06.g.lo = N3.frac (-142224438617) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-568897754468 : Int) * 274877906944 = (-142224438617 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.lo))) = q11EdgeS003G017082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P06.g.hi = N3.frac (-568897754465) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-568897754465 : Int) * 1099511627776 = (-568897754465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P06AtanValue.hi))) = q11EdgeS003G017082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P06.l.lo = N3.frac (366269408867) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (366269408867 : Int) * 1099511627776 = (366269408867 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.lo) = q11EdgeS003G017082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P06.l.hi = N3.frac (91567352217) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (91567352217 : Int) * 274877906944 = (91567352217 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P06LogValue.hi) = q11EdgeS003G017082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P06.a.lo = N3.frac (749090151179) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (749090151179 : Int) * 549755813888 = (749090151179 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G017082P06AtanValue.lo = q11EdgeS003G017082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P06.a.hi = N3.frac (187272537795) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (187272537795 : Int) * 137438953472 = (187272537795 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G017082P06AtanValue.hi = q11EdgeS003G017082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P06_exact : edge (q11EdgeS003G017082X - pinnedEdge 6) q11EdgeS003G017082Y = q11EdgeS003G017082P06 := by
  rw [q11EdgeS003G017082P06U_exact]
  exact q11EdgeS003G017082P06AtU_exact

end Li2Lean.P0.Q11Data
end
