/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082P08U : Rat := ((5715678775843441000679 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082P08LogArgument : Rat := ((33910931917475237440705334498076392878461041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082P08AtanArgument : Rat := ((5715678775843441000679 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082P08U_exact : q11EdgeS003G006082X - pinnedEdge 8 = q11EdgeS003G006082P08U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (40 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (5715678775843441000679 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 8) = N3.frac (5715678775843441000679) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P08U = N3.frac (5715678775843441000679) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5715678775843441000679 : Int) * 5047365536463761605000 = (5715678775843441000679 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 8) = q11EdgeS003G006082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P08LogArgument_exact : q11EdgeS003G006082P08U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P08LogArgument := by
  have hBridge1 : q11EdgeS003G006082P08U = N3.frac (5715678775843441000679) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5715678775843441000679 : Int) * (5715678775843441000679 : Int) * (25475898858682115980209165386272176025000000 : Int) = (32668983868627176276802834498076392878461041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082P08U * q11EdgeS003G006082P08U) = N3.frac (32668983868627176276802834498076392878461041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08U ^ 2) = (q11EdgeS003G006082P08U * q11EdgeS003G006082P08U) := pow_two q11EdgeS003G006082P08U
  have hBridge8 : (q11EdgeS003G006082P08U ^ 2) = N3.frac (32668983868627176276802834498076392878461041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32668983868627176276802834498076392878461041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (33910931917475237440705334498076392878461041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P08U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P08LogArgument = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33910931917475237440705334498076392878461041 : Int) * 25475898858682115980209165386272176025000000 = (33910931917475237440705334498076392878461041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082P08U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P08AtanArgument_exact : q11EdgeS003G006082P08U / q11EdgeS003G006082Y = q11EdgeS003G006082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P08U = N3.frac (5715678775843441000679) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5715678775843441000679 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (5715678775843441000679 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P08U / q11EdgeS003G006082Y) = N3.frac (5715678775843441000679) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P08AtanArgument = N3.frac (5715678775843441000679) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5715678775843441000679 : Int) * 1114427229050000000000 = (5715678775843441000679 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P08U / q11EdgeS003G006082Y) = q11EdgeS003G006082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P08LogK : Int := 0
def q11EdgeS003G006082P08LogDown : Rat := ((182944791069 : Rat) / 137438953472)
def q11EdgeS003G006082P08LogUp : Rat := ((1463558328553 : Rat) / 1099511627776)
def q11EdgeS003G006082P08LogY : Rat := ((45505837597 : Rat) / 320383744541)
theorem q11EdgeS003G006082P08LogK_exact : logRed q11EdgeS003G006082P08LogArgument = q11EdgeS003G006082P08LogK := by
  have hBridge1 : q11EdgeS003G006082P08LogArgument = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3618591285347804206391209073346494083716561 : Int) * 33910931917475237440705334498076392878461041 + (-4816701596881220003101259714780821125040613 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P08LogArgument.num = (33910931917475237440705334498076392878461041 : Int) ∧ q11EdgeS003G006082P08LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (3618591285347804206391209073346494083716561) (-4816701596881220003101259714780821125040613) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33910931917475237440705334498076392878461041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33910931917475237440705334498076392878461041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33910931917475237440705334498076392878461041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33910931917475237440705334498076392878461041 : Int) * 1 * (25475898858682115980209165386272176025000000 : Int) = (33910931917475237440705334498076392878461041 : Int) * 25475898858682115980209165386272176025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P08LogArgument / pow2z (0 : Int)) = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33910931917475237440705334498076392878461041 : Int) * 3 ≤ (4 : Int) * 25475898858682115980209165386272176025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170799682302751598720658050859525464616877 rfl
  have hBridge42 : (q11EdgeS003G006082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt45 : (2 : Int) * 25475898858682115980209165386272176025000000 ≤ (33910931917475237440705334498076392878461041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50780998035061480361697672721684826585383123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33910931917475237440705334498076392878461041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G006082P08LogDown_exact : rdn (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK) = q11EdgeS003G006082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogArgument = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33910931917475237440705334498076392878461041 : Int) * 1 * (25475898858682115980209165386272176025000000 : Int) = (33910931917475237440705334498076392878461041 : Int) * 25475898858682115980209165386272176025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK) = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25475898858682115980209165386272176025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463558328552 : Int) * 25475898858682115980209165386272176025000000 ≤ (33910931917475237440705334498076392878461041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11709101112487411463103285302265953909474816 rfl
  have hInt18 : (33910931917475237440705334498076392878461041 : Int) * 1099511627776 < ((1463558328552 : Int)+1) * 25475898858682115980209165386272176025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13766797746194704517105880084006222115525183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK)) = N3.frac (1463558328552) 1099511627776 := root129_rdn_cert (1463558328552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P08LogDown = N3.frac (182944791069) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463558328552 : Int) * 137438953472 = (182944791069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK)) = q11EdgeS003G006082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P08LogUp_exact : rup (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK) = q11EdgeS003G006082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogArgument = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33910931917475237440705334498076392878461041 : Int) * 1 * (25475898858682115980209165386272176025000000 : Int) = (33910931917475237440705334498076392878461041 : Int) * 25475898858682115980209165386272176025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK) = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25475898858682115980209165386272176025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463558328553 : Int)-1) * 25475898858682115980209165386272176025000000 < (33910931917475237440705334498076392878461041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11709101112487411463103285302265953909474815 rfl
  have hInt18 : (33910931917475237440705334498076392878461041 : Int) * 1099511627776 ≤ (1463558328553 : Int) * 25475898858682115980209165386272176025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13766797746194704517105880084006222115525184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK)) = N3.frac (1463558328553) 1099511627776 := root129_rup_cert (1463558328553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P08LogUp = N3.frac (1463558328553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463558328553 : Int) * 1099511627776 = (1463558328553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P08LogArgument / pow2z q11EdgeS003G006082P08LogK)) = q11EdgeS003G006082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P08LogY_exact : logCoordinate q11EdgeS003G006082P08LogDown = q11EdgeS003G006082P08LogY := by
  have hBridge1 : q11EdgeS003G006082P08LogDown = N3.frac (182944791069) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((182944791069 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (45505837597 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P08LogDown - (1 : Rat)) = N3.frac (45505837597) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((182944791069 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (320383744541 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P08LogDown + (1 : Rat)) = N3.frac (320383744541) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45505837597 : Int) * 137438953472 * (320383744541 : Int) = (45505837597 : Int) * 137438953472 * (320383744541 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P08LogDown - (1 : Rat)) / (q11EdgeS003G006082P08LogDown + (1 : Rat))) = N3.frac (45505837597) (320383744541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P08LogDown = ((q11EdgeS003G006082P08LogDown - (1 : Rat)) / (q11EdgeS003G006082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P08LogDown = N3.frac (45505837597) (320383744541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt23 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45505837597 : Int) * 320383744541 = (45505837597 : Int) * 320383744541 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P08LogDown = q11EdgeS003G006082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P08LogH0 : Rat := ((516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244 : Rat) / 512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045)
def q11EdgeS003G006082P08LogH1 : Rat := ((1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311 : Rat) / 4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445)
def q11EdgeS003G006082P08LogH2 : Rat := ((9875913462793697842230199476501615652847599899809633601837948066904544 : Rat) / 48667086949810215302598728655161996701663357960371888936819244577455845)
def q11EdgeS003G006082P08LogH3 : Rat := ((13762542273333199024242748909088800472895778075 : Rat) / 94825338419686265314452295907067925666407573849)
def q11EdgeS003G006082P08LogH4 : Rat := ((104340019338716460810652 : Rat) / 923811693895014725706129)
def q11EdgeS003G006082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P08LogP1 : Rat := ((2070781255404538734409 : Rat) / 102645743766112747300681)
def q11EdgeS003G006082P08LogP2 : Rat := ((4288135007734797481434812994227235440579281 : Rat) / 10536148713298473923828032878563102851823063761)
def q11EdgeS003G006082P08LogP3 : Rat := ((8879789594661215344780383651925742282941515084268468857567179929 : Rat) / 1081490821106893673391082859003599926703630176897153087484872101721241)
def q11EdgeS003G006082P08LogP4 : Rat := ((18388101844560711655932035716811538758075709056591949599756330477409887946172846476961 : Rat) / 111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121)
def q11EdgeS003G006082P08LogP5 : Rat := ((38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049 : Rat) / 11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401)
def q11EdgeS003G006082P08LogP6 : Rat := ((78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041 : Rat) / 1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081)
theorem q11EdgeS003G006082P08LogH6_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 6 0 = q11EdgeS003G006082P08LogH6 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P08LogH5_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 5 1 = q11EdgeS003G006082P08LogH5 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070781255404538734409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 102645743766112747300681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH6)) = q11EdgeS003G006082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 5 0 q11EdgeS003G006082P08LogH6 q11EdgeS003G006082P08LogH5 q11EdgeS003G006082P08LogH6_exact hBridge32
theorem q11EdgeS003G006082P08LogH4_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 4 2 = q11EdgeS003G006082P08LogH4 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH4 = N3.frac (104340019338716460810652) (923811693895014725706129) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070781255404538734409 : Int) * (1 : Int) * (102645743766112747300681 : Int) = (188252841400412612219 : Int) * 102645743766112747300681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH5) = N3.frac (188252841400412612219) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (923811693895014725706129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102645743766112747300681 + (188252841400412612219 : Int) * 9) * (923811693895014725706129 : Int) = (104340019338716460810652 : Int) * 9 * 102645743766112747300681 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH5)) = N3.frac (104340019338716460810652) (923811693895014725706129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (923811693895014725706129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (923811693895014725706129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104340019338716460810652 : Int) * 923811693895014725706129 = (104340019338716460810652 : Int) * 923811693895014725706129 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH5)) = q11EdgeS003G006082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 4 1 q11EdgeS003G006082P08LogH5 q11EdgeS003G006082P08LogH4 q11EdgeS003G006082P08LogH5_exact hBridge32
theorem q11EdgeS003G006082P08LogH3_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 3 3 = q11EdgeS003G006082P08LogH3 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH3 = N3.frac (13762542273333199024242748909088800472895778075) (94825338419686265314452295907067925666407573849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P08LogH4 = N3.frac (104340019338716460810652) (923811693895014725706129) := rfl
  have hInt19 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (923811693895014725706129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94825338419686265314452295907067925666407573849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070781255404538734409 : Int) * (104340019338716460810652 : Int) * (94825338419686265314452295907067925666407573849 : Int) = (216065356235161122178135208079096806266124668 : Int) * 102645743766112747300681 * 923811693895014725706129 := rfl
  have hBridge23 : ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH4) = N3.frac (216065356235161122178135208079096806266124668) (94825338419686265314452295907067925666407573849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94825338419686265314452295907067925666407573849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94825338419686265314452295907067925666407573849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94825338419686265314452295907067925666407573849 + (216065356235161122178135208079096806266124668 : Int) * 7) * (94825338419686265314452295907067925666407573849 : Int) = (13762542273333199024242748909088800472895778075 : Int) * 7 * 94825338419686265314452295907067925666407573849 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH4)) = N3.frac (13762542273333199024242748909088800472895778075) (94825338419686265314452295907067925666407573849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94825338419686265314452295907067925666407573849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94825338419686265314452295907067925666407573849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13762542273333199024242748909088800472895778075 : Int) * 94825338419686265314452295907067925666407573849 = (13762542273333199024242748909088800472895778075 : Int) * 94825338419686265314452295907067925666407573849 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH4)) = q11EdgeS003G006082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 3 2 q11EdgeS003G006082P08LogH4 q11EdgeS003G006082P08LogH3 q11EdgeS003G006082P08LogH4_exact hBridge32
theorem q11EdgeS003G006082P08LogH2_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 2 4 = q11EdgeS003G006082P08LogH2 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH2 = N3.frac (9875913462793697842230199476501615652847599899809633601837948066904544) (48667086949810215302598728655161996701663357960371888936819244577455845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P08LogH3 = N3.frac (13762542273333199024242748909088800472895778075) (94825338419686265314452295907067925666407573849) := rfl
  have hInt19 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94825338419686265314452295907067925666407573849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9733417389962043060519745731032399340332671592074377787363848915491169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070781255404538734409 : Int) * (13762542273333199024242748909088800472895778075 : Int) * (9733417389962043060519745731032399340332671592074377787363848915491169 : Int) = (28499214566330956342090749093843262502985661547051162894819830282675 : Int) * 102645743766112747300681 * 94825338419686265314452295907067925666407573849 := rfl
  have hBridge23 : ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH3) = N3.frac (28499214566330956342090749093843262502985661547051162894819830282675) (9733417389962043060519745731032399340332671592074377787363848915491169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9733417389962043060519745731032399340332671592074377787363848915491169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48667086949810215302598728655161996701663357960371888936819244577455845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9733417389962043060519745731032399340332671592074377787363848915491169 + (28499214566330956342090749093843262502985661547051162894819830282675 : Int) * 5) * (48667086949810215302598728655161996701663357960371888936819244577455845 : Int) = (9875913462793697842230199476501615652847599899809633601837948066904544 : Int) * 5 * 9733417389962043060519745731032399340332671592074377787363848915491169 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH3)) = N3.frac (9875913462793697842230199476501615652847599899809633601837948066904544) (48667086949810215302598728655161996701663357960371888936819244577455845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48667086949810215302598728655161996701663357960371888936819244577455845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48667086949810215302598728655161996701663357960371888936819244577455845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9875913462793697842230199476501615652847599899809633601837948066904544 : Int) * 48667086949810215302598728655161996701663357960371888936819244577455845 = (9875913462793697842230199476501615652847599899809633601837948066904544 : Int) * 48667086949810215302598728655161996701663357960371888936819244577455845 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH3)) = q11EdgeS003G006082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 2 3 q11EdgeS003G006082P08LogH3 q11EdgeS003G006082P08LogH2 q11EdgeS003G006082P08LogH3_exact hBridge32
theorem q11EdgeS003G006082P08LogH1_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 1 5 = q11EdgeS003G006082P08LogH1 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH1 = N3.frac (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311) (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P08LogH2 = N3.frac (9875913462793697842230199476501615652847599899809633601837948066904544) (48667086949810215302598728655161996701663357960371888936819244577455845) := rfl
  have hInt19 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48667086949810215302598728655161996701663357960371888936819244577455845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070781255404538734409 : Int) * (9875913462793697842230199476501615652847599899809633601837948066904544 : Int) * (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) = (20450856478750518957195611705407317721394975175312379691526340781922939316817752287971254496 : Int) * 102645743766112747300681 * 48667086949810215302598728655161996701663357960371888936819244577455845 := rfl
  have hBridge23 : ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH2) = N3.frac (20450856478750518957195611705407317721394975175312379691526340781922939316817752287971254496) (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 + (20450856478750518957195611705407317721394975175312379691526340781922939316817752287971254496 : Int) * 3) * (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) = (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311 : Int) * 3 * 4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH2)) = N3.frac (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311) (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311 : Int) * 4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 = (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311 : Int) * 4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH2)) = q11EdgeS003G006082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 1 4 q11EdgeS003G006082P08LogH2 q11EdgeS003G006082P08LogH1 q11EdgeS003G006082P08LogH2_exact hBridge32
theorem q11EdgeS003G006082P08LogH0_exact : hsum (q11EdgeS003G006082P08LogY ^ 2) 0 6 = q11EdgeS003G006082P08LogH0 := by
  have hBridge1 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt2 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge6 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge8 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P08LogH0 = N3.frac (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244) (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P08LogH1 = N3.frac (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311) (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445) := rfl
  have hInt19 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2070781255404538734409 : Int) * (1685607302109866833945675571357316495361476997707431067275178516181841973593195739938043231311 : Int) * (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) = (3490524005182127634986997105954053261192237801322217451943612756498181383364743612713380987626794180171480781880199 : Int) * 102645743766112747300681 * 4995469336893348944965439878955727532920246067596356062750956526199757102829133962950215930445 := rfl
  have hBridge23 : ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH1) = N3.frac (3490524005182127634986997105954053261192237801322217451943612756498181383364743612713380987626794180171480781880199) (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 + (3490524005182127634986997105954053261192237801322217451943612756498181383364743612713380987626794180171480781880199 : Int) * 1) * (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) = (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244 : Int) * 1 * 512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH1)) = N3.frac (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244) (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244 : Int) * 512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 = (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244 : Int) * 512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P08LogY ^ 2) * q11EdgeS003G006082P08LogH1)) = q11EdgeS003G006082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 0 5 q11EdgeS003G006082P08LogH1 q11EdgeS003G006082P08LogH0 q11EdgeS003G006082P08LogH1_exact hBridge32
theorem q11EdgeS003G006082P08LogP0_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P08LogP0 := by
  have hBridge1 : q11EdgeS003G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P08LogP1_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P08LogP1 := by
  have hBridge1 : q11EdgeS003G006082P08LogP1 = N3.frac (2070781255404538734409) (102645743766112747300681) := rfl
  have hBridge2 : q11EdgeS003G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt4 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge8 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge10 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2070781255404538734409 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 1 * 102645743766112747300681 := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogP0 * (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2070781255404538734409 : Int) * 102645743766112747300681 = (2070781255404538734409 : Int) * 102645743766112747300681 := rfl
  have hBridge19 : (q11EdgeS003G006082P08LogP0 * (q11EdgeS003G006082P08LogY ^ 2)) = q11EdgeS003G006082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 0 q11EdgeS003G006082P08LogP0 q11EdgeS003G006082P08LogP1 q11EdgeS003G006082P08LogP0_exact hBridge19
theorem q11EdgeS003G006082P08LogP2_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P08LogP2 := by
  have hBridge1 : q11EdgeS003G006082P08LogP2 = N3.frac (4288135007734797481434812994227235440579281) (10536148713298473923828032878563102851823063761) := rfl
  have hBridge2 : q11EdgeS003G006082P08LogP1 = N3.frac (2070781255404538734409) (102645743766112747300681) := rfl
  have hBridge3 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt4 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge8 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge10 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge9.trans hBridge8
  have hInt11 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10536148713298473923828032878563102851823063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070781255404538734409 : Int) * (2070781255404538734409 : Int) * (10536148713298473923828032878563102851823063761 : Int) = (4288135007734797481434812994227235440579281 : Int) * 102645743766112747300681 * 102645743766112747300681 := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogP1 * (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (4288135007734797481434812994227235440579281) (10536148713298473923828032878563102851823063761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10536148713298473923828032878563102851823063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10536148713298473923828032878563102851823063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4288135007734797481434812994227235440579281 : Int) * 10536148713298473923828032878563102851823063761 = (4288135007734797481434812994227235440579281 : Int) * 10536148713298473923828032878563102851823063761 := rfl
  have hBridge19 : (q11EdgeS003G006082P08LogP1 * (q11EdgeS003G006082P08LogY ^ 2)) = q11EdgeS003G006082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 1 q11EdgeS003G006082P08LogP1 q11EdgeS003G006082P08LogP2 q11EdgeS003G006082P08LogP1_exact hBridge19
theorem q11EdgeS003G006082P08LogP3_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P08LogP3 := by
  have hBridge1 : q11EdgeS003G006082P08LogP3 = N3.frac (8879789594661215344780383651925742282941515084268468857567179929) (1081490821106893673391082859003599926703630176897153087484872101721241) := rfl
  have hBridge2 : q11EdgeS003G006082P08LogP2 = N3.frac (4288135007734797481434812994227235440579281) (10536148713298473923828032878563102851823063761) := rfl
  have hBridge3 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt4 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge8 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge10 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge9.trans hBridge8
  have hInt11 : (10536148713298473923828032878563102851823063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1081490821106893673391082859003599926703630176897153087484872101721241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4288135007734797481434812994227235440579281 : Int) * (2070781255404538734409 : Int) * (1081490821106893673391082859003599926703630176897153087484872101721241 : Int) = (8879789594661215344780383651925742282941515084268468857567179929 : Int) * 10536148713298473923828032878563102851823063761 * 102645743766112747300681 := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogP2 * (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (8879789594661215344780383651925742282941515084268468857567179929) (1081490821106893673391082859003599926703630176897153087484872101721241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1081490821106893673391082859003599926703630176897153087484872101721241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1081490821106893673391082859003599926703630176897153087484872101721241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8879789594661215344780383651925742282941515084268468857567179929 : Int) * 1081490821106893673391082859003599926703630176897153087484872101721241 = (8879789594661215344780383651925742282941515084268468857567179929 : Int) * 1081490821106893673391082859003599926703630176897153087484872101721241 := rfl
  have hBridge19 : (q11EdgeS003G006082P08LogP2 * (q11EdgeS003G006082P08LogY ^ 2)) = q11EdgeS003G006082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 2 q11EdgeS003G006082P08LogP2 q11EdgeS003G006082P08LogP3 q11EdgeS003G006082P08LogP2_exact hBridge19
theorem q11EdgeS003G006082P08LogP4_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P08LogP4 := by
  have hBridge1 : q11EdgeS003G006082P08LogP4 = N3.frac (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961) (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121) := rfl
  have hBridge2 : q11EdgeS003G006082P08LogP3 = N3.frac (8879789594661215344780383651925742282941515084268468857567179929) (1081490821106893673391082859003599926703630176897153087484872101721241) := rfl
  have hBridge3 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt4 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge8 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge10 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge9.trans hBridge8
  have hInt11 : (1081490821106893673391082859003599926703630176897153087484872101721241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8879789594661215344780383651925742282941515084268468857567179929 : Int) * (2070781255404538734409 : Int) * (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 : Int) = (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961 : Int) * 1081490821106893673391082859003599926703630176897153087484872101721241 * 102645743766112747300681 := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogP3 * (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961) (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961 : Int) * 111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 = (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961 : Int) * 111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 := rfl
  have hBridge19 : (q11EdgeS003G006082P08LogP3 * (q11EdgeS003G006082P08LogY ^ 2)) = q11EdgeS003G006082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 3 q11EdgeS003G006082P08LogP3 q11EdgeS003G006082P08LogP4 q11EdgeS003G006082P08LogP3_exact hBridge19
theorem q11EdgeS003G006082P08LogP5_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P08LogP5 := by
  have hBridge1 : q11EdgeS003G006082P08LogP5 = N3.frac (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049) (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401) := rfl
  have hBridge2 : q11EdgeS003G006082P08LogP4 = N3.frac (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961) (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121) := rfl
  have hBridge3 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt4 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge8 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge10 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge9.trans hBridge8
  have hInt11 : (111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18388101844560711655932035716811538758075709056591949599756330477409887946172846476961 : Int) * (2070781255404538734409 : Int) * (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 : Int) = (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049 : Int) * 111010429708741087665898663976793945176005468168807912505576811693327935618425199176671465121 * 102645743766112747300681 := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogP4 * (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049) (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049 : Int) * 11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 = (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049 : Int) * 11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 := rfl
  have hBridge19 : (q11EdgeS003G006082P08LogP4 * (q11EdgeS003G006082P08LogY ^ 2)) = q11EdgeS003G006082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 4 q11EdgeS003G006082P08LogP4 q11EdgeS003G006082P08LogP5 q11EdgeS003G006082P08LogP4_exact hBridge19
theorem q11EdgeS003G006082P08LogP6_exact : (q11EdgeS003G006082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P08LogP6 := by
  have hBridge1 : q11EdgeS003G006082P08LogP6 = N3.frac (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041) (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081) := rfl
  have hBridge2 : q11EdgeS003G006082P08LogP5 = N3.frac (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049) (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401) := rfl
  have hBridge3 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hInt4 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge8 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge10 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge9.trans hBridge8
  have hInt11 : (11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38077736622185944854946457850218943214127083199184142385039168370028936936702530308570895795005857316451049 : Int) * (2070781255404538734409 : Int) * (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 : Int) = (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041 : Int) * 11394748123249507821287075725348771923853976827213465538706913219281170060175946704644840969189251677004750191047401 * 102645743766112747300681 := rfl
  have hBridge15 : (q11EdgeS003G006082P08LogP5 * (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041) (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041 : Int) * 1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 = (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041 : Int) * 1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 := rfl
  have hBridge19 : (q11EdgeS003G006082P08LogP5 * (q11EdgeS003G006082P08LogY ^ 2)) = q11EdgeS003G006082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08LogY ^ 2) 5 q11EdgeS003G006082P08LogP5 q11EdgeS003G006082P08LogP6 q11EdgeS003G006082P08LogP5_exact hBridge19
def q11EdgeS003G006082P08LogPositive : QI := ⟨((39308169529 : Rat) / 137438953472), ((78616339069 : Rat) / 274877906944)⟩
theorem q11EdgeS003G006082P08LogPositive_exact : logPos q11EdgeS003G006082P08LogArgument q11EdgeS003G006082P08LogK = q11EdgeS003G006082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P08LogArgument q11EdgeS003G006082P08LogK q11EdgeS003G006082P08LogDown q11EdgeS003G006082P08LogUp q11EdgeS003G006082P08LogY q11EdgeS003G006082P08LogH0 q11EdgeS003G006082P08LogP6 q11EdgeS003G006082P08LogPositive
    q11EdgeS003G006082P08LogDown_exact q11EdgeS003G006082P08LogUp_exact q11EdgeS003G006082P08LogY_exact q11EdgeS003G006082P08LogH0_exact q11EdgeS003G006082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P08LogDown = N3.frac (182944791069) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G006082P08LogUp = N3.frac (1463558328553) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P08LogY = N3.frac (45505837597) (320383744541) := rfl
  have hBridge7 : q11EdgeS003G006082P08LogH0 = N3.frac (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244) (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045) := rfl
  have hBridge8 : q11EdgeS003G006082P08LogP6 = N3.frac (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041) (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (182944791069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182944791068 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (320383744541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320383744540 rfl
  have hInt15 : (0 : Int) * 320383744541 ≤ (45505837597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45505837597 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G006082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45505837597 : Int) * (516254189551409979592905404746648789834621195025928166693754707624150834091282345321731224601143119645385239379013244 : Int) * (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) = (23492579308497316813719837521784552760210856588863951357753946159298825571189985479683973821583549903136840933682345811576134668 : Int) * 320383744541 * 512763665546227851957918407640694736573428957224605949241811094867652652707917601709017843613516325465213758597133045 := rfl
  have hBridge21 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0) = N3.frac (23492579308497316813719837521784552760210856588863951357753946159298825571189985479683973821583549903136840933682345811576134668) (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (23492579308497316813719837521784552760210856588863951357753946159298825571189985479683973821583549903136840933682345811576134668 : Int) * (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) = (46985158616994633627439675043569105520421713177727902715507892318597651142379970959367947643167099806273681867364691623152269336 : Int) * 1 * 164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) = N3.frac (46985158616994633627439675043569105520421713177727902715507892318597651142379970959367947643167099806273681867364691623152269336) (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (374728002973857664837260452348180437954970218386705997656787777022245320871339924369893131088850847674431940712577153175495601496781086539347587087821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45505837597 : Int) * (78850663245453591112385151667568890395908849248096362271278702123230626364406090829139291803593686376474524815825635377860445041 : Int) * (374728002973857664837260452348180437954970218386705997656787777022245320871339924369893131088850847674431940712577153175495601496781086539347587087821 : Int) = (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * 320383744541 * 1169622396138463094202282367936700549017915282767947894632656412261597772694158694088902580484091451383183990490711708269507479514870580081 := rfl
  have hBridge31 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) = N3.frac (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477) (374728002973857664837260452348180437954970218386705997656787777022245320871339924369893131088850847674431940712577153175495601496781086539347587087821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (320383744541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45505837597 : Int) * (45505837597 : Int) * (102645743766112747300681 : Int) = (2070781255404538734409 : Int) * 320383744541 * 320383744541 := rfl
  have hBridge36 : (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) = N3.frac (2070781255404538734409) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G006082P08LogY ^ 2) = (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogY) := pow_two q11EdgeS003G006082P08LogY
  have hBridge38 : (q11EdgeS003G006082P08LogY ^ 2) = N3.frac (2070781255404538734409) (102645743766112747300681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 102645743766112747300681 - (2070781255404538734409 : Int) * 1) * (102645743766112747300681 : Int) = (100574962510708208566272 : Int) * 1 * 102645743766112747300681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2)) = N3.frac (100574962510708208566272) (102645743766112747300681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (374728002973857664837260452348180437954970218386705997656787777022245320871339924369893131088850847674431940712577153175495601496781086539347587087821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (102645743766112747300681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (367168218262261848680994031808269572608671318792383542735816203305802334449322194500924201365596464136826024120940617505832968474091798655388931325952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (100574962510708208566272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * 102645743766112747300681 * (367168218262261848680994031808269572608671318792383542735816203305802334449322194500924201365596464136826024120940617505832968474091798655388931325952 : Int) = (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * 374728002973857664837260452348180437954970218386705997656787777022245320871339924369893131088850847674431940712577153175495601496781086539347587087821 * (100574962510708208566272 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))) = N3.frac (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477) (367168218262261848680994031808269572608671318792383542735816203305802334449322194500924201365596464136826024120940617505832968474091798655388931325952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (367168218262261848680994031808269572608671318792383542735816203305802334449322194500924201365596464136826024120940617505832968474091798655388931325952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * (183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 : Int) = (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * 1 * 367168218262261848680994031808269572608671318792383542735816203305802334449322194500924201365596464136826024120940617505832968474091798655388931325952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2)))) = N3.frac (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477) (183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G006082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G006082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G006082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1463558328553 : Int) * 137438953472 - (182944791069 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G006082P08LogUp - q11EdgeS003G006082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463558328552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182944791069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1463558328552 : Int) = (1 : Int) * 1099511627776 * (182944791069 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G006082P08LogUp - q11EdgeS003G006082P08LogDown) / q11EdgeS003G006082P08LogDown) = N3.frac (1) (1463558328552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((46985158616994633627439675043569105520421713177727902715507892318597651142379970959367947643167099806273681867364691623152269336 : Int) * 183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 - (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * 164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345) * (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) = (787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077 : Int) * 164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 * 183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) = N3.frac (787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077) (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G006082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077 : Int) * 1 + (0 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) * (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) = (787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogK : Rat) * L2.lo)) = N3.frac (787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077) (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((46985158616994633627439675043569105520421713177727902715507892318597651142379970959367947643167099806273681867364691623152269336 : Int) * 183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 + (3588165476063348065760641287098603658165721127099028622923286676344671964315250110628443688105927513222401127676707698974255141365890006477 : Int) * 164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345) * (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) = (787588427797808151769472704427801681835049637804873837656410454786641813368199888759810719939119470529769304335168027862214536886448938878420308336387 : Int) * 164281143232269427347864897795677844998104752719860168801277218454257543689494464794019357824283502752580057816342316024269457345 * 183584109131130924340497015904134786304335659396191771367908101652901167224661097250462100682798232068413012060470308752916484237045899327694465662976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) = N3.frac (787588427797808151769472704427801681835049637804873837656410454786641813368199888759810719939119470529769304335168027862214536886448938878420308336387) (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463558328552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((787588427797808151769472704427801681835049637804873837656410454786641813368199888759810719939119470529769304335168027862214536886448938878420308336387 : Int) * 1463558328552 + (1 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) * (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) = (787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 * 1463558328552 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogUp - q11EdgeS003G006082P08LogDown) / q11EdgeS003G006082P08LogDown)) = N3.frac (787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707) (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G006082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707 : Int) * 1 + (0 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) * (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Int) = (787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogUp - q11EdgeS003G006082P08LogDown) / q11EdgeS003G006082P08LogDown)) + ((q11EdgeS003G006082P08LogK : Rat) * L2.hi)) = N3.frac (787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707) (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314465356232 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 ≤ (787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320046201045747508904109014581735828541300272325246981704528250750341736892846271718435497675312076498331475610532012542655431235701868262170948534272 rfl
  have hInt114 : (787588427690163187487572262454982443222091528059902203843439596098943213077859729830353216620266159886591478938495994031913305917221284637443608142077 : Int) * 1099511627776 < ((314465356232 : Int)+1) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2433715435921216356203346223980285966023734618617629588814093274043175771477070187038496012566661404527863705296522618751091832319986621653246036410367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogK : Rat) * L2.lo))) = N3.frac (314465356232) 1099511627776 := root129_rdn_cert (314465356232 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314465356276 : Int)-1) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 < (787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333974416461572782694091492687045701803677810767919678949281087641791319097622382434843877796328629353915561039221358640370398197818426354373473861631 rfl
  have hInt118 : (787588427799689704136224941553987622505606488029990149909514365385827213838308912285431173019288367911759222625713780736729148677555963042656153640707 : Int) * 1099511627776 ≤ (314465356276 : Int) * 2753761636966963865107455238562021794565034890942876570518621524793517508369916458756931510241973481026195180907054631293747263555688489915416984944640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419787220505391082413363745874976092761357080174956891569340437151726189272294076322087632445644851672279619867833272653376865357870063561043511083008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogUp - q11EdgeS003G006082P08LogDown) / q11EdgeS003G006082P08LogDown)) + ((q11EdgeS003G006082P08LogK : Rat) * L2.hi))) = N3.frac (314465356276) 1099511627776 := root129_rup_cert (314465356276 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G006082P08LogPositive.lo = N3.frac (39308169529) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G006082P08LogPositive.hi = N3.frac (78616339069) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314465356232 : Int) * 137438953472 = (39308169529 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogK : Rat) * L2.lo))) = q11EdgeS003G006082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314465356276 : Int) * 274877906944 = (78616339069 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P08LogY * q11EdgeS003G006082P08LogP6) / ((1 : Rat) - (q11EdgeS003G006082P08LogY ^ 2))))) + ((q11EdgeS003G006082P08LogUp - q11EdgeS003G006082P08LogDown) / q11EdgeS003G006082P08LogDown)) + ((q11EdgeS003G006082P08LogK : Rat) * L2.hi))) = q11EdgeS003G006082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G006082P08LogValue : QI := ⟨((39308169529 : Rat) / 137438953472), ((78616339069 : Rat) / 274877906944)⟩
theorem q11EdgeS003G006082P08LogValue_exact : logI q11EdgeS003G006082P08LogArgument = q11EdgeS003G006082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P08LogArgument q11EdgeS003G006082P08LogK q11EdgeS003G006082P08LogPositive q11EdgeS003G006082P08LogValue q11EdgeS003G006082P08LogK_exact q11EdgeS003G006082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P08LogArgument = N3.frac (33910931917475237440705334498076392878461041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (33910931917475237440705334498076392878461041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33910931917475237440705334498076392878461040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P08LogPositive.lo = N3.frac (39308169529) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G006082P08LogPositive.hi = N3.frac (78616339069) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G006082P08LogValue.lo = N3.frac (39308169529) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G006082P08LogValue.hi = N3.frac (78616339069) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39308169529 : Int) * 137438953472 = (39308169529 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G006082P08LogPositive.lo = q11EdgeS003G006082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78616339069 : Int) * 274877906944 = (78616339069 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G006082P08LogPositive.hi = q11EdgeS003G006082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P08AtanMagnitude : Rat := ((5715678775843441000679 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082P08AtanReduced : Rat := ((1114427229050000000000 : Rat) / 5715678775843441000679)
def q11EdgeS003G006082P08AtanRatio : Rat := ((-1257969859643441000679 : Rat) / 23977142332423764002716)
def q11EdgeS003G006082P08AtanDown : Rat := ((-57686294259 : Rat) / 1099511627776)
def q11EdgeS003G006082P08AtanUp : Rat := ((-28843147129 : Rat) / 549755813888)
def q11EdgeS003G006082P08AtanIndex : Nat := 1
theorem q11EdgeS003G006082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P08AtanArgument = q11EdgeS003G006082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P08AtanArgument = N3.frac (5715678775843441000679) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (5715678775843441000679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5715678775843441000679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P08AtanMagnitude = N3.frac (5715678775843441000679) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5715678775843441000679 : Int) * 1114427229050000000000 = (5715678775843441000679 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082P08AtanArgument = q11EdgeS003G006082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P08AtanMagnitude = q11EdgeS003G006082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P08AtanMagnitude = N3.frac (5715678775843441000679) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (5715678775843441000679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4601251546793441000678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (5715678775843441000679 : Int) = (1114427229050000000000 : Int) * 1 * (5715678775843441000679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P08AtanMagnitude) = N3.frac (1114427229050000000000) (5715678775843441000679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P08AtanReduced = N3.frac (1114427229050000000000) (5715678775843441000679) := rfl
  have hInt14 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 5715678775843441000679 = (1114427229050000000000 : Int) * 5715678775843441000679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P08AtanMagnitude) = q11EdgeS003G006082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P08AtanIndex_exact : atIdx q11EdgeS003G006082P08AtanReduced = q11EdgeS003G006082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P08AtanReduced = N3.frac (1114427229050000000000) (5715678775843441000679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5715678775843441000679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5715678775843441000678 rfl
  have hInt12 : (1 : Int) * 5715678775843441000679 ≤ (1114427229050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3199739056556558999321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5715678775843441000679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5715678775843441000678 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1114427229050000000000 : Int) * 8 < (3 : Int) * 5715678775843441000679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8231618495130323002036 rfl
  have hBridge25 : q11EdgeS003G006082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G006082P08AtanIndex]
theorem q11EdgeS003G006082P08AtanRatio_exact : (q11EdgeS003G006082P08AtanReduced - (q11EdgeS003G006082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P08AtanReduced * ((q11EdgeS003G006082P08AtanIndex : Rat) / 4)) = q11EdgeS003G006082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P08AtanReduced = N3.frac (1114427229050000000000) (5715678775843441000679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G006082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G006082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22862715103373764002716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 4 - (1 : Int) * 5715678775843441000679) * (22862715103373764002716 : Int) = (-1257969859643441000679 : Int) * 5715678775843441000679 * 4 := rfl
  have hBridge16 : (q11EdgeS003G006082P08AtanReduced - ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1257969859643441000679) (22862715103373764002716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (1 : Int) * (5715678775843441000679 : Int) = (278606807262500000000 : Int) * 5715678775843441000679 * 4 := rfl
  have hBridge22 : (q11EdgeS003G006082P08AtanReduced * ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (278606807262500000000) (5715678775843441000679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5715678775843441000679 + (278606807262500000000 : Int) * 1) * (5715678775843441000679 : Int) = (5994285583105941000679 : Int) * 1 * 5715678775843441000679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P08AtanReduced * ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5994285583105941000679) (5715678775843441000679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22862715103373764002716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5715678775843441000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23977142332423764002716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5994285583105941000679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1257969859643441000679 : Int) * 5715678775843441000679 * (23977142332423764002716 : Int) = (-1257969859643441000679 : Int) * 22862715103373764002716 * (5994285583105941000679 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P08AtanReduced - ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P08AtanReduced * ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1257969859643441000679) (23977142332423764002716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P08AtanRatio = N3.frac (-1257969859643441000679) (23977142332423764002716) := rfl
  have hInt35 : (23977142332423764002716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23977142332423764002716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1257969859643441000679 : Int) * 23977142332423764002716 = (-1257969859643441000679 : Int) * 23977142332423764002716 := rfl
  have hBridge38 : ((q11EdgeS003G006082P08AtanReduced - ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P08AtanReduced * ((q11EdgeS003G006082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P08AtanDown_exact : rdn q11EdgeS003G006082P08AtanRatio = q11EdgeS003G006082P08AtanDown := by
  have hBridge1 : q11EdgeS003G006082P08AtanRatio = N3.frac (-1257969859643441000679) (23977142332423764002716) := rfl
  have hInt2 : 0 < (23977142332423764002716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57686294259 : Int) * 23977142332423764002716 ≤ (-1257969859643441000679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8416781326661239947540 rfl
  have hInt4 : (-1257969859643441000679 : Int) * 1099511627776 < ((-57686294259 : Int)+1) * 23977142332423764002716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15560361005762524055175 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P08AtanRatio) = N3.frac (-57686294259) 1099511627776 := root129_rdn_cert (-57686294259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57686294259 : Int) * 1099511627776 = (-57686294259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P08AtanRatio) = q11EdgeS003G006082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P08AtanUp_exact : rup q11EdgeS003G006082P08AtanRatio = q11EdgeS003G006082P08AtanUp := by
  have hBridge1 : q11EdgeS003G006082P08AtanRatio = N3.frac (-1257969859643441000679) (23977142332423764002716) := rfl
  have hInt2 : 0 < (23977142332423764002716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57686294258 : Int)-1) * 23977142332423764002716 < (-1257969859643441000679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416781326661239947539 rfl
  have hInt4 : (-1257969859643441000679 : Int) * 1099511627776 ≤ (-57686294258 : Int) * 23977142332423764002716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15560361005762524055176 rfl
  have hBridge5 : (rup q11EdgeS003G006082P08AtanRatio) = N3.frac (-57686294258) 1099511627776 := root129_rup_cert (-57686294258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P08AtanUp = N3.frac (-28843147129) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57686294258 : Int) * 549755813888 = (-28843147129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P08AtanRatio) = q11EdgeS003G006082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P08AtanH0 : Rat := ((90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G006082P08AtanH1 : Rat := ((74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G006082P08AtanH2 : Rat := ((12343664140150413687421575179039584207278803983719311625555282454955014207 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G006082P08AtanH3 : Rat := ((1458379720921563207001805023289948127652981490245 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G006082P08AtanH4 : Rat := ((1206203148986627044957837 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G006082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P08AtanP1 : Rat := ((3327708545335936359081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P08AtanP2 : Rat := ((11073644162701813610492917331642598571164561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P08AtanP3 : Rat := ((36849860308232235140411198710670155897399036598032420496437728441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P08AtanP4 : Rat := ((122625595042139950625786614247658463360318251079739108425569050863476117367911742322721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P08AtanP5 : Rat := ((408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P08AtanP6 : Rat := ((1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P08AtanH6_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 6 0 = q11EdgeS003G006082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P08AtanH5_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 5 1 = q11EdgeS003G006082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3327708545335936359081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH6)) = q11EdgeS003G006082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P08AtanDown ^ 2) 5 0 q11EdgeS003G006082P08AtanH6 q11EdgeS003G006082P08AtanH5 q11EdgeS003G006082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7a197703f6a65af : q11EdgeS003G006082P08AtanH4 = N3.frac (1206203148986627044957837) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanH4_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 4 2 = q11EdgeS003G006082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH4 = N3.frac (1206203148986627044957837) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7a197703f6a65af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3327708545335936359081 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-302518958666903305371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH5) = N3.frac (-302518958666903305371) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-302518958666903305371 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206203148986627044957837 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH5)) = N3.frac (1206203148986627044957837) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206203148986627044957837 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206203148986627044957837 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH5)) = q11EdgeS003G006082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P08AtanDown ^ 2) 4 1 q11EdgeS003G006082P08AtanH5 q11EdgeS003G006082P08AtanH4 q11EdgeS003G006082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ae40f5ab06a0a09 : q11EdgeS003G006082P08AtanH3 = N3.frac (1458379720921563207001805023289948127652981490245) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanH3_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 3 3 = q11EdgeS003G006082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH3 = N3.frac (1458379720921563207001805023289948127652981490245) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ae40f5ab06a0a09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P08AtanH4 = N3.frac (1206203148986627044957837) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7a197703f6a65af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3327708545335936359081 : Int) * (1206203148986627044957837 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-445988058477101600268544203762127428993007533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH4) = N3.frac (-445988058477101600268544203762127428993007533) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-445988058477101600268544203762127428993007533 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1458379720921563207001805023289948127652981490245 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH4)) = N3.frac (1458379720921563207001805023289948127652981490245) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1458379720921563207001805023289948127652981490245 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1458379720921563207001805023289948127652981490245 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH4)) = q11EdgeS003G006082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P08AtanDown ^ 2) 3 2 q11EdgeS003G006082P08AtanH4 q11EdgeS003G006082P08AtanH3 q11EdgeS003G006082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9835d495b17847c : q11EdgeS003G006082P08AtanH2 = N3.frac (12343664140150413687421575179039584207278803983719311625555282454955014207) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanH2_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 2 4 = q11EdgeS003G006082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH2 = N3.frac (12343664140150413687421575179039584207278803983719311625555282454955014207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9835d495b17847c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P08AtanH3 = N3.frac (1458379720921563207001805023289948127652981490245) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ae40f5ab06a0a09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-3327708545335936359081 : Int) * (1458379720921563207001805023289948127652981490245 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-4853062659655323932301465232169080702716658882004216259192190818664845 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH3) = N3.frac (-4853062659655323932301465232169080702716658882004216259192190818664845) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-4853062659655323932301465232169080702716658882004216259192190818664845 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12343664140150413687421575179039584207278803983719311625555282454955014207 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH3)) = N3.frac (12343664140150413687421575179039584207278803983719311625555282454955014207) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12343664140150413687421575179039584207278803983719311625555282454955014207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12343664140150413687421575179039584207278803983719311625555282454955014207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH3)) = q11EdgeS003G006082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P08AtanDown ^ 2) 2 3 q11EdgeS003G006082P08AtanH3 q11EdgeS003G006082P08AtanH2 q11EdgeS003G006082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca1510de7270e1f7 : q11EdgeS003G006082P08AtanH1 = N3.frac (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanH1_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 1 5 = q11EdgeS003G006082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH1 = N3.frac (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca1510de7270e1f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P08AtanH2 = N3.frac (12343664140150413687421575179039584207278803983719311625555282454955014207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9835d495b17847c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-3327708545335936359081 : Int) * (12343664140150413687421575179039584207278803983719311625555282454955014207 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-41076116639935294801878567222498280832181205838972143206833097743399055550034445675344208463767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH2) = N3.frac (-41076116639935294801878567222498280832181205838972143206833097743399055550034445675344208463767) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-41076116639935294801878567222498280832181205838972143206833097743399055550034445675344208463767 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH2)) = N3.frac (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH2)) = q11EdgeS003G006082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P08AtanDown ^ 2) 1 4 q11EdgeS003G006082P08AtanH2 q11EdgeS003G006082P08AtanH1 q11EdgeS003G006082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d292084760a355a3 : q11EdgeS003G006082P08AtanH0 = N3.frac (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanH0_exact : hsum (-q11EdgeS003G006082P08AtanDown ^ 2) 0 6 = q11EdgeS003G006082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge8 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (-3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P08AtanH0 = N3.frac (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d292084760a355a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P08AtanH1 = N3.frac (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca1510de7270e1f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-3327708545335936359081 : Int) * (74636317907312046999420124014266829168598114664965930518525956980547493235672315913777640417388859 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-82789304297523956558135469007849925571344494844008800019281571564591041475237608568603523641381316242848332484477626193 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH1) = N3.frac (-82789304297523956558135469007849925571344494844008800019281571564591041475237608568603523641381316242848332484477626193) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-82789304297523956558135469007849925571344494844008800019281571564591041475237608568603523641381316242848332484477626193 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH1)) = N3.frac (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P08AtanDown ^ 2)) * q11EdgeS003G006082P08AtanH1)) = q11EdgeS003G006082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P08AtanDown ^ 2) 0 5 q11EdgeS003G006082P08AtanH1 q11EdgeS003G006082P08AtanH0 q11EdgeS003G006082P08AtanH1_exact hBridge33
theorem q11EdgeS003G006082P08AtanP0_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a6ecaff94f0b0c99 : q11EdgeS003G006082P08AtanP1 = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanP1_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP1 = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6ecaff94f0b0c99
  have hBridge2 : q11EdgeS003G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge10 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3327708545335936359081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08AtanP0 * (q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3327708545335936359081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3327708545335936359081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P08AtanP0 * (q11EdgeS003G006082P08AtanDown ^ 2)) = q11EdgeS003G006082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08AtanDown ^ 2) 0 q11EdgeS003G006082P08AtanP0 q11EdgeS003G006082P08AtanP1 q11EdgeS003G006082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a057ffb909a127c : q11EdgeS003G006082P08AtanP2 = N3.frac (11073644162701813610492917331642598571164561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanP2_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP2 = N3.frac (11073644162701813610492917331642598571164561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a057ffb909a127c
  have hBridge2 : q11EdgeS003G006082P08AtanP1 = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6ecaff94f0b0c99
  have hBridge3 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge10 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3327708545335936359081 : Int) * (3327708545335936359081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11073644162701813610492917331642598571164561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08AtanP1 * (q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (11073644162701813610492917331642598571164561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11073644162701813610492917331642598571164561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11073644162701813610492917331642598571164561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P08AtanP1 * (q11EdgeS003G006082P08AtanDown ^ 2)) = q11EdgeS003G006082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08AtanDown ^ 2) 1 q11EdgeS003G006082P08AtanP1 q11EdgeS003G006082P08AtanP2 q11EdgeS003G006082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ce7db41001d4021 : q11EdgeS003G006082P08AtanP3 = N3.frac (36849860308232235140411198710670155897399036598032420496437728441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanP3_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP3 = N3.frac (36849860308232235140411198710670155897399036598032420496437728441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ce7db41001d4021
  have hBridge2 : q11EdgeS003G006082P08AtanP2 = N3.frac (11073644162701813610492917331642598571164561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a057ffb909a127c
  have hBridge3 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge10 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11073644162701813610492917331642598571164561 : Int) * (3327708545335936359081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36849860308232235140411198710670155897399036598032420496437728441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08AtanP2 * (q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (36849860308232235140411198710670155897399036598032420496437728441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36849860308232235140411198710670155897399036598032420496437728441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36849860308232235140411198710670155897399036598032420496437728441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P08AtanP2 * (q11EdgeS003G006082P08AtanDown ^ 2)) = q11EdgeS003G006082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08AtanDown ^ 2) 2 q11EdgeS003G006082P08AtanP2 q11EdgeS003G006082P08AtanP3 q11EdgeS003G006082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_617943de1c3fa268 : q11EdgeS003G006082P08AtanP4 = N3.frac (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanP4_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP4 = N3.frac (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_617943de1c3fa268
  have hBridge2 : q11EdgeS003G006082P08AtanP3 = N3.frac (36849860308232235140411198710670155897399036598032420496437728441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ce7db41001d4021
  have hBridge3 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge10 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36849860308232235140411198710670155897399036598032420496437728441 : Int) * (3327708545335936359081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08AtanP3 * (q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P08AtanP3 * (q11EdgeS003G006082P08AtanDown ^ 2)) = q11EdgeS003G006082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08AtanDown ^ 2) 3 q11EdgeS003G006082P08AtanP3 q11EdgeS003G006082P08AtanP4 q11EdgeS003G006082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_233101fa905d59b9 : q11EdgeS003G006082P08AtanP5 = N3.frac (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanP5_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP5 = N3.frac (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_233101fa905d59b9
  have hBridge2 : q11EdgeS003G006082P08AtanP4 = N3.frac (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_617943de1c3fa268
  have hBridge3 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge10 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122625595042139950625786614247658463360318251079739108425569050863476117367911742322721 : Int) * (3327708545335936359081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08AtanP4 * (q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P08AtanP4 * (q11EdgeS003G006082P08AtanDown ^ 2)) = q11EdgeS003G006082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08AtanDown ^ 2) 4 q11EdgeS003G006082P08AtanP4 q11EdgeS003G006082P08AtanP5 q11EdgeS003G006082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_938c4af7e8fc9449 : q11EdgeS003G006082P08AtanP6 = N3.frac (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanP6_exact : (q11EdgeS003G006082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P08AtanP6 = N3.frac (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_938c4af7e8fc9449
  have hBridge2 : q11EdgeS003G006082P08AtanP5 = N3.frac (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_233101fa905d59b9
  have hBridge3 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57686294259 : Int) * (-57686294259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3327708545335936359081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P08AtanDown ^ 2) = (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanDown) := pow_two q11EdgeS003G006082P08AtanDown
  have hBridge10 : (q11EdgeS003G006082P08AtanDown ^ 2) = N3.frac (3327708545335936359081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408062240498633144711905833358631677467685082248363861359608780137779861401255879805131319006986946840979401 : Int) * (3327708545335936359081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P08AtanP5 * (q11EdgeS003G006082P08AtanDown ^ 2)) = N3.frac (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P08AtanP5 * (q11EdgeS003G006082P08AtanDown ^ 2)) = q11EdgeS003G006082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P08AtanDown ^ 2) 5 q11EdgeS003G006082P08AtanP5 q11EdgeS003G006082P08AtanP6 q11EdgeS003G006082P08AtanP5_exact hBridge19
def q11EdgeS003G006082P08AtanSeries : QI := ⟨((-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729 : Rat) / (455 * 2 ^ 520)), ((-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G006082P08AtanShifted : QI := ⟨((28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951 : Rat) / (43392181396484375 * 2 ^ 520)), ((28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G006082P08AtanPositive : QI := ⟨((205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423 : Rat) / (43392181396484375 * 2 ^ 520)), ((205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G006082P08AtanValue : QI := ⟨((1515385389611 : Rat) / 1099511627776), ((1515385389613 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_076f392aaba53c43 : q11EdgeS003G006082P08AtanSeries.lo = N3.frac (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1545dc516443b61 : q11EdgeS003G006082P08AtanSeries.hi = N3.frac (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanSeries_exact : atser q11EdgeS003G006082P08AtanRatio = q11EdgeS003G006082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P08AtanRatio q11EdgeS003G006082P08AtanDown q11EdgeS003G006082P08AtanUp q11EdgeS003G006082P08AtanH0 q11EdgeS003G006082P08AtanP6 q11EdgeS003G006082P08AtanSeries
    q11EdgeS003G006082P08AtanDown_exact q11EdgeS003G006082P08AtanUp_exact q11EdgeS003G006082P08AtanH0_exact q11EdgeS003G006082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P08AtanDown = N3.frac (-57686294259) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P08AtanUp = N3.frac (-28843147129) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082P08AtanH0 = N3.frac (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d292084760a355a3
  have hBridge7 : q11EdgeS003G006082P08AtanP6 = N3.frac (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_938c4af7e8fc9449
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57686294259 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57686294258 rfl
  have hBridge11 : q11EdgeS003G006082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-57686294259 : Int) * (90295956428744276681399035551097565675968358254178814149053795907358075729114204203468983841163442784013762686561684641967 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-5208839112946385110505296756599416404002488959023690589405989957132787859789687957097926510441070477352128095442791725211269422567453 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanH0) = N3.frac (-5208839112946385110505296756599416404002488959023690589405989957132787859789687957097926510441070477352128095442791725211269422567453) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G006082P08AtanDown) = N3.frac (57686294259) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57686294259) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57686294259 : Int) * (1357912204736229519829576809494491716947923449019513866279578836475961558147920461132851132169250548794478236198532659660060290481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) = N3.frac (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) / (13 : Rat)) = N3.frac (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-5208839112946385110505296756599416404002488959023690589405989957132787859789687957097926510441070477352128095442791725211269422567453 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanH0) - (((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) / (13 : Rat))) = N3.frac (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-5208839112946385110505296756599416404002488959023690589405989957132787859789687957097926510441070477352128095442791725211269422567453 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (78332923020301589559051243363941634223496049459145861923334562323541161023293078769836622901956688149255509247719860549172136826367982648579 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-81862301220172803162016297528811620496993120562394890095683509326351704887933299801940559084648377353840427120708496368838679660220681459321793978643211266199 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanH0) + (((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) / (13 : Rat))) = N3.frac (-81862301220172803162016297528811620496993120562394890095683509326351704887933299801940559084648377353840427120708496368838679660220681459321793978643211266199) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28843147129 : Int) * 1099511627776 - (-57686294259 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G006082P08AtanUp - q11EdgeS003G006082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-81862301220172803162016297528811620496993120562394890095683509326351704887933299801940559084648377353840427120708496368838679660220681459321793978643211266199 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanH0) + (((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P08AtanUp - q11EdgeS003G006082P08AtanDown)) = N3.frac (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G006082P08AtanSeries.lo = N3.frac (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_076f392aaba53c43
  have hBridge53 : q11EdgeS003G006082P08AtanSeries.hi = N3.frac (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1545dc516443b61
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanH0) - (((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) / (13 : Rat))) = q11EdgeS003G006082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G006082P08AtanDown * q11EdgeS003G006082P08AtanH0) + (((-q11EdgeS003G006082P08AtanDown) * q11EdgeS003G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P08AtanUp - q11EdgeS003G006082P08AtanDown)) = q11EdgeS003G006082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4f27fd2adad6f5ea : q11EdgeS003G006082P08AtanShifted.lo = N3.frac (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40bfb5cdb1678cc0 : q11EdgeS003G006082P08AtanShifted.hi = N3.frac (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanShifted_exact : atanS q11EdgeS003G006082P08AtanReduced = q11EdgeS003G006082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P08AtanReduced q11EdgeS003G006082P08AtanRatio q11EdgeS003G006082P08AtanIndex q11EdgeS003G006082P08AtanSeries q11EdgeS003G006082P08AtanShifted
    q11EdgeS003G006082P08AtanIndex_exact q11EdgeS003G006082P08AtanRatio_exact q11EdgeS003G006082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082P08AtanSeries.lo = N3.frac (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_076f392aaba53c43
  have hBridge9 : q11EdgeS003G006082P08AtanSeries.hi = N3.frac (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1545dc516443b61
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-81862301220172808645320908949922889630580156038309285740406971466562039521352662449821830715163891242404030257676666816724327000610919901371371824401996666729 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G006082P08AtanSeries.lo) = N3.frac (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-81862301218752407571622521063532993757437229893279277940770947452710788471303755660777565727493638076946538273830775115178439646803252630387717808828849236119 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G006082P08AtanSeries.hi) = N3.frac (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082P08AtanShifted.lo = N3.frac (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f27fd2adad6f5ea
  have hBridge21 : q11EdgeS003G006082P08AtanShifted.hi = N3.frac (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40bfb5cdb1678cc0
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G006082P08AtanSeries.lo) = q11EdgeS003G006082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G006082P08AtanSeries.hi) = q11EdgeS003G006082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53f74fa7847a14f7 : q11EdgeS003G006082P08AtanPositive.lo = N3.frac (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c85de9cf9439ea9e : q11EdgeS003G006082P08AtanPositive.hi = N3.frac (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P08AtanPositive_exact : atanP q11EdgeS003G006082P08AtanMagnitude = q11EdgeS003G006082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P08AtanMagnitude q11EdgeS003G006082P08AtanReduced q11EdgeS003G006082P08AtanShifted q11EdgeS003G006082P08AtanPositive
    q11EdgeS003G006082P08AtanReduced_exact q11EdgeS003G006082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P08AtanMagnitude = N3.frac (5715678775843441000679) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (5715678775843441000679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4601251546793441000678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P08AtanShifted.lo = N3.frac (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f27fd2adad6f5ea
  have hBridge24 : q11EdgeS003G006082P08AtanShifted.hi = N3.frac (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40bfb5cdb1678cc0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (28679946487732942552699638700202332930230764826673894840085263953483633254445136777916605173895269206006485119128590690695204125217130639030022466997560009141821946816987417 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P08AtanShifted.hi) = N3.frac (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (28679946487597482550103558795479230046561894758256150993812450435396584245949482894652665589533602844276552656403251418762549060110663290798654924719936021605895015161822951 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P08AtanShifted.lo) = N3.frac (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P08AtanPositive.lo = N3.frac (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f74fa7847a14f7
  have hBridge46 : q11EdgeS003G006082P08AtanPositive.hi = N3.frac (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c85de9cf9439ea9e
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P08AtanShifted.hi) = q11EdgeS003G006082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P08AtanShifted.lo) = q11EdgeS003G006082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P08AtanValue_exact : atanI q11EdgeS003G006082P08AtanArgument = q11EdgeS003G006082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P08AtanArgument q11EdgeS003G006082P08AtanMagnitude q11EdgeS003G006082P08AtanPositive q11EdgeS003G006082P08AtanValue
    q11EdgeS003G006082P08AtanMagnitude_exact q11EdgeS003G006082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P08AtanArgument = N3.frac (5715678775843441000679) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (5715678775843441000679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5715678775843441000679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P08AtanPositive.lo = N3.frac (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f74fa7847a14f7
  have hBridge10 : q11EdgeS003G006082P08AtanPositive.hi = N3.frac (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c85de9cf9439ea9e
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1515385389611 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77086690768719312791663264313516473689158186233928110143575307280504664332363578374768157561529976753873599256167957932573334650982380174189978783945353730029870678433333248 rfl
  have hInt13 : (205273315920958945628845498955003712089258455516072838067872133285633711737319526379746081166507633334262977769738612283145495020840769314577086340867237406448934818154184423 : Int) * 1099511627776 < ((1515385389611 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71852581890555142293936866892139287736699026861031337777914449967869423404049113872420631639298662396491744871636025298346050521855405209736469221371254269970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P08AtanPositive.lo) = N3.frac (1515385389611) 1099511627776 := root129_rdn_cert (1515385389611 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1515385389613 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77087266881204170191586716955657616566787696630081839600222850251811345020335022053806816040268415868098619214181860521697925189433660284566342359319251398114314428721659903 rfl
  have hInt17 : (205273315921094405632186275223023187248355326240518860721274232869195557985422629049251891189551363157228854178468094750829976806586256578963050809009050320904493989835931929 : Int) * 1099511627776 ≤ (1515385389613 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71852005778070284894013414249998144859069516464877608321266906996562742716077670193381973160560223282266724913622122709221459983404125099360105645997356601885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS003G006082P08AtanPositive.hi) = N3.frac (1515385389613) 1099511627776 := root129_rup_cert (1515385389613 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P08AtanValue.lo = N3.frac (1515385389611) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082P08AtanValue.hi = N3.frac (1515385389613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1515385389611 : Int) * 1099511627776 = (1515385389611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P08AtanPositive.lo) = q11EdgeS003G006082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1515385389613 : Int) * 1099511627776 = (1515385389613 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P08AtanPositive.hi) = q11EdgeS003G006082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P08 : EV := ⟨⟨((-366228384501 : Rat) / 549755813888), ((-45778548061 : Rat) / 68719476736)⟩, ⟨((39308169529 : Rat) / 274877906944), ((78616339069 : Rat) / 549755813888)⟩, ⟨((1515385389611 : Rat) / 1099511627776), ((1515385389613 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082P08AtU_exact : edge q11EdgeS003G006082P08U q11EdgeS003G006082Y = q11EdgeS003G006082P08 := by
  refine q11Edge082_exact q11EdgeS003G006082P08U q11EdgeS003G006082Y q11EdgeS003G006082P08LogArgument q11EdgeS003G006082P08AtanArgument q11EdgeS003G006082P08LogValue q11EdgeS003G006082P08AtanValue q11EdgeS003G006082P08
    q11EdgeS003G006082P08LogArgument_exact q11EdgeS003G006082P08AtanArgument_exact q11EdgeS003G006082P08LogValue_exact q11EdgeS003G006082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P08U = N3.frac (5715678775843441000679) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (5715678775843441000679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5715678775843441000679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P08LogValue.lo = N3.frac (39308169529) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G006082P08LogValue.hi = N3.frac (78616339069) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39308169529 : Int) * (274877906944 : Int) = (39308169529 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) = N3.frac (39308169529) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78616339069 : Int) * (549755813888 : Int) = (78616339069 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) = N3.frac (78616339069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P08AtanValue.lo = N3.frac (1515385389611) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082P08AtanValue.hi = N3.frac (1515385389613) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39308169529 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235569737415 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235569737415) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (277481854848887700257478017024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5715678775843441000679 : Int) * (-235569737415 : Int) * (277481854848887700257478017024000 : Int) = (-269288189674785608335999373340957 : Int) * 5047365536463761605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) - (1 : Rat))) = N3.frac (-269288189674785608335999373340957) (277481854848887700257478017024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1515385389611 : Int) * (8671307964027740633046188032 : Int) = (2638729282323502167811796875 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.lo) = N3.frac (2638729282323502167811796875) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (277481854848887700257478017024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277481854848887700257478017024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-269288189674785608335999373340957 : Int) * 8671307964027740633046188032 + (2638729282323502167811796875 : Int) * 277481854848887700257478017024000) * (277481854848887700257478017024000 : Int) = (-184848852640433538966021873340957 : Int) * 277481854848887700257478017024000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.lo)) = N3.frac (-184848852640433538966021873340957) (277481854848887700257478017024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78616339069 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-471139474819 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) - (1 : Rat)) = N3.frac (-471139474819) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2774818548488877002574780170240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5715678775843441000679 : Int) * (-471139474819 : Int) * (2774818548488877002574780170240000 : Int) = (-2692881896684983616825715882402101 : Int) * 5047365536463761605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2692881896684983616825715882402101) (2774818548488877002574780170240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1515385389613 : Int) * (8671307964027740633046188032 : Int) = (2638729282326984752902578125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.hi) = N3.frac (2638729282326984752902578125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2774818548488877002574780170240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2774818548488877002574780170240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2692881896684983616825715882402101 : Int) * 8671307964027740633046188032 + (2638729282326984752902578125 : Int) * 2774818548488877002574780170240000) * (2774818548488877002574780170240000 : Int) = (-1848488526340348495896890882402101 : Int) * 2774818548488877002574780170240000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.hi)) = N3.frac (-1848488526340348495896890882402101) (2774818548488877002574780170240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277481854848887700257478017024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-732456769002 : Int) * 277481854848887700257478017024000 ≤ (-184848852640433538966021873340957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89195821255557926104460970426368 rfl
  have hInt80 : (-184848852640433538966021873340957 : Int) * 1099511627776 < ((-732456769002 : Int)+1) * 277481854848887700257478017024000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188286033593329774153017046597631 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.lo))) = N3.frac (-732456769002) 1099511627776 := root129_rdn_cert (-732456769002 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2774818548488877002574780170240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-732456768976 : Int)-1) * 2774818548488877002574780170240000 < (-1848488526340348495896890882402101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875828218380242152653347172122623 rfl
  have hInt84 : (-1848488526340348495896890882402101 : Int) * 1099511627776 ≤ (-732456768976 : Int) * 2774818548488877002574780170240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898990330108634849921432998117376 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.hi))) = N3.frac (-732456768976) 1099511627776 := root129_rup_cert (-732456768976 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P08.g.lo = N3.frac (-366228384501) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-732456769002 : Int) * 549755813888 = (-366228384501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.lo))) = q11EdgeS003G006082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P08.g.hi = N3.frac (-45778548061) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-732456768976 : Int) * 68719476736 = (-45778548061 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P08AtanValue.hi))) = q11EdgeS003G006082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P08.l.lo = N3.frac (39308169529) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39308169529 : Int) * 274877906944 = (39308169529 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.lo) = q11EdgeS003G006082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P08.l.hi = N3.frac (78616339069) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78616339069 : Int) * 549755813888 = (78616339069 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P08LogValue.hi) = q11EdgeS003G006082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P08.a.lo = N3.frac (1515385389611) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1515385389611 : Int) * 1099511627776 = (1515385389611 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082P08AtanValue.lo = q11EdgeS003G006082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P08.a.hi = N3.frac (1515385389613) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1515385389613 : Int) * 1099511627776 = (1515385389613 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082P08AtanValue.hi = q11EdgeS003G006082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P08_exact : edge (q11EdgeS003G006082X - pinnedEdge 8) q11EdgeS003G006082Y = q11EdgeS003G006082P08 := by
  rw [q11EdgeS003G006082P08U_exact]
  exact q11EdgeS003G006082P08AtU_exact

end Li2Lean.P0.Q11Data
end
