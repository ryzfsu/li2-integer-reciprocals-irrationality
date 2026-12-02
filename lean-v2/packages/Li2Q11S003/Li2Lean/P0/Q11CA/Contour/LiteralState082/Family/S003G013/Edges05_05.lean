/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082P05U : Rat := ((948568520236549520557 : Rat) / 633346156616709402500)
def q11EdgeS003G013082P05LogArgument : Rat := ((927137287529810868330288056955746565590249 : Rat) / 401127354101157395265194067131907006250000)
def q11EdgeS003G013082P05AtanArgument : Rat := ((948568520236549520557 : Rat) / 165393621237500000000)
theorem q11EdgeS003G013082P05U_exact : q11EdgeS003G013082X - pinnedEdge 5 = q11EdgeS003G013082P05U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (28 : Int) * 1266692313233418805000) * (633346156616709402500 : Int) = (948568520236549520557 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 5) = N3.frac (948568520236549520557) (633346156616709402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P05U = N3.frac (948568520236549520557) (633346156616709402500) := rfl
  have hInt9 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (948568520236549520557 : Int) * 633346156616709402500 = (948568520236549520557 : Int) * 633346156616709402500 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 5) = q11EdgeS003G013082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P05LogArgument_exact : q11EdgeS003G013082P05U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P05LogArgument := by
  have hBridge1 : q11EdgeS003G013082P05U = N3.frac (948568520236549520557) (633346156616709402500) := rfl
  have hInt2 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (948568520236549520557 : Int) * (948568520236549520557 : Int) * (401127354101157395265194067131907006250000 : Int) = (899782237583757257298881806955746565590249 : Int) * 633346156616709402500 * 633346156616709402500 := rfl
  have hBridge6 : (q11EdgeS003G013082P05U * q11EdgeS003G013082P05U) = N3.frac (899782237583757257298881806955746565590249) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05U ^ 2) = (q11EdgeS003G013082P05U * q11EdgeS003G013082P05U) := pow_two q11EdgeS003G013082P05U
  have hBridge8 : (q11EdgeS003G013082P05U ^ 2) = N3.frac (899782237583757257298881806955746565590249) (401127354101157395265194067131907006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((899782237583757257298881806955746565590249 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 401127354101157395265194067131907006250000) * (401127354101157395265194067131907006250000 : Int) = (927137287529810868330288056955746565590249 : Int) * 401127354101157395265194067131907006250000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P05U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (927137287529810868330288056955746565590249) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P05LogArgument = N3.frac (927137287529810868330288056955746565590249) (401127354101157395265194067131907006250000) := rfl
  have hInt23 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (927137287529810868330288056955746565590249 : Int) * 401127354101157395265194067131907006250000 = (927137287529810868330288056955746565590249 : Int) * 401127354101157395265194067131907006250000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P05U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P05AtanArgument_exact : q11EdgeS003G013082P05U / q11EdgeS003G013082Y = q11EdgeS003G013082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P05U = N3.frac (948568520236549520557) (633346156616709402500) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (948568520236549520557 : Int) * 253338462646683761 * (165393621237500000000 : Int) = (948568520236549520557 : Int) * 633346156616709402500 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P05U / q11EdgeS003G013082Y) = N3.frac (948568520236549520557) (165393621237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P05AtanArgument = N3.frac (948568520236549520557) (165393621237500000000) := rfl
  have hInt10 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (948568520236549520557 : Int) * 165393621237500000000 = (948568520236549520557 : Int) * 165393621237500000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P05U / q11EdgeS003G013082Y) = q11EdgeS003G013082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P05LogK : Int := 1
def q11EdgeS003G013082P05LogDown : Rat := ((1270666557343 : Rat) / 1099511627776)
def q11EdgeS003G013082P05LogUp : Rat := ((39708329917 : Rat) / 34359738368)
def q11EdgeS003G013082P05LogY : Rat := ((171154929567 : Rat) / 2370178185119)
theorem q11EdgeS003G013082P05LogK_exact : logRed q11EdgeS003G013082P05LogArgument = q11EdgeS003G013082P05LogK := by
  have hBridge1 : q11EdgeS003G013082P05LogArgument = N3.frac (927137287529810868330288056955746565590249) (401127354101157395265194067131907006250000) := rfl
  have hInt2 : (401127354101157395265194067131907006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-93869531870907905298521446406527845027751 : Int) * 927137287529810868330288056955746565590249 + (216963371534465929748651198667495187208496 : Int) * 401127354101157395265194067131907006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P05LogArgument.num = (927137287529810868330288056955746565590249 : Int) ∧ q11EdgeS003G013082P05LogArgument.den = (401127354101157395265194067131907006250000 : Nat) := N3.canonical hInt2 (-93869531870907905298521446406527845027751) (216963371534465929748651198667495187208496) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 927137287529810868330288056955746565590249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (927137287529810868330288056955746565590249 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 927137287529810868330288056955746565590249 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 401127354101157395265194067131907006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (401127354101157395265194067131907006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 401127354101157395265194067131907006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802254708202314790530388134263814012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (927137287529810868330288056955746565590249 : Int) * 1 * (802254708202314790530388134263814012500000 : Int) = (927137287529810868330288056955746565590249 : Int) * 401127354101157395265194067131907006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P05LogArgument / pow2z (1 : Int)) = N3.frac (927137287529810868330288056955746565590249) (802254708202314790530388134263814012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802254708202314790530388134263814012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802254708202314790530388134263814012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (927137287529810868330288056955746565590249 : Int) * 3 ≤ (4 : Int) * 802254708202314790530388134263814012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427606970219826557130688366188016353229253 rfl
  have hBridge42 : (q11EdgeS003G013082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802254708202314790530388134263814012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802254708202314790530388134263814012499999 rfl
  have hInt45 : (2 : Int) * 802254708202314790530388134263814012500000 ≤ (927137287529810868330288056955746565590249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176902446184803023930087902339611671770747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 927137287529810868330288056955746565590249 : Int) - (Nat.log2 401127354101157395265194067131907006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G013082P05LogDown_exact : rdn (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK) = q11EdgeS003G013082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogArgument = N3.frac (927137287529810868330288056955746565590249) (401127354101157395265194067131907006250000) := rfl
  have hInt10 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802254708202314790530388134263814012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (927137287529810868330288056955746565590249 : Int) * 1 * (802254708202314790530388134263814012500000 : Int) = (927137287529810868330288056955746565590249 : Int) * 401127354101157395265194067131907006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK) = N3.frac (927137287529810868330288056955746565590249) (802254708202314790530388134263814012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802254708202314790530388134263814012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270666557343 : Int) * 802254708202314790530388134263814012500000 ≤ (927137287529810868330288056955746565590249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79334736432561115807694525238059435656224 rfl
  have hInt18 : (927137287529810868330288056955746565590249 : Int) * 1099511627776 < ((1270666557343 : Int)+1) * 802254708202314790530388134263814012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722919971769753674722693609025754576843775 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK)) = N3.frac (1270666557343) 1099511627776 := root129_rdn_cert (1270666557343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P05LogDown = N3.frac (1270666557343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270666557343 : Int) * 1099511627776 = (1270666557343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK)) = q11EdgeS003G013082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P05LogUp_exact : rup (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK) = q11EdgeS003G013082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogArgument = N3.frac (927137287529810868330288056955746565590249) (401127354101157395265194067131907006250000) := rfl
  have hInt10 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802254708202314790530388134263814012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (927137287529810868330288056955746565590249 : Int) * 1 * (802254708202314790530388134263814012500000 : Int) = (927137287529810868330288056955746565590249 : Int) * 401127354101157395265194067131907006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK) = N3.frac (927137287529810868330288056955746565590249) (802254708202314790530388134263814012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802254708202314790530388134263814012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270666557344 : Int)-1) * 802254708202314790530388134263814012500000 < (927137287529810868330288056955746565590249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79334736432561115807694525238059435656223 rfl
  have hInt18 : (927137287529810868330288056955746565590249 : Int) * 1099511627776 ≤ (1270666557344 : Int) * 802254708202314790530388134263814012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722919971769753674722693609025754576843776 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK)) = N3.frac (1270666557344) 1099511627776 := root129_rup_cert (1270666557344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P05LogUp = N3.frac (39708329917) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270666557344 : Int) * 34359738368 = (39708329917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P05LogArgument / pow2z q11EdgeS003G013082P05LogK)) = q11EdgeS003G013082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P05LogY_exact : logCoordinate q11EdgeS003G013082P05LogDown = q11EdgeS003G013082P05LogY := by
  have hBridge1 : q11EdgeS003G013082P05LogDown = N3.frac (1270666557343) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1270666557343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (171154929567 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P05LogDown - (1 : Rat)) = N3.frac (171154929567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1270666557343 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2370178185119 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P05LogDown + (1 : Rat)) = N3.frac (2370178185119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171154929567 : Int) * 1099511627776 * (2370178185119 : Int) = (171154929567 : Int) * 1099511627776 * (2370178185119 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P05LogDown - (1 : Rat)) / (q11EdgeS003G013082P05LogDown + (1 : Rat))) = N3.frac (171154929567) (2370178185119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P05LogDown = ((q11EdgeS003G013082P05LogDown - (1 : Rat)) / (q11EdgeS003G013082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P05LogDown = N3.frac (171154929567) (2370178185119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt23 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171154929567 : Int) * 2370178185119 = (171154929567 : Int) * 2370178185119 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P05LogDown = q11EdgeS003G013082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P05LogH0 : Rat := ((2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092 : Rat) / 2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385)
def q11EdgeS003G013082P05LogH1 : Rat := ((384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489 : Rat) / 1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355)
def q11EdgeS003G013082P05LogH2 : Rat := ((13702438804238511227232186669159816777055463978854459972387450672100204297312 : Rat) / 68256923408167780302662169010947882480202622536227142417018284835699706933185)
def q11EdgeS003G013082P05LogH3 : Rat := ((348563564721572849500091056859730526849626825548215 : Rat) / 2430047213367828247490345765183911698070876766931917)
def q11EdgeS003G013082P05LogH4 : Rat := ((62058837010589725540753172 : Rat) / 556156718292185666671371939)
def q11EdgeS003G013082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P05LogP1 : Rat := ((29294009915084730807489 : Rat) / 5617744629213996633044161)
def q11EdgeS003G013082P05LogP2 : Rat := ((858139016905082517454384623816607737978485121 : Rat) / 31559054719062704512861633314076775299621776193921)
def q11EdgeS003G013082P05LogP3 : Rat := ((25138332869738550692042087993679339163907031865941657491811301871169 : Rat) / 177290710151085143643278361067397097351175642951239330953294246326492745281)
def q11EdgeS003G013082P05LogP4 : Rat := ((736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641 : Rat) / 995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241)
def q11EdgeS003G013082P05LogP5 : Rat := ((21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449 : Rat) / 5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801)
def q11EdgeS003G013082P05LogP6 : Rat := ((631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561 : Rat) / 31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961)
theorem q11EdgeS003G013082P05LogH6_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 6 0 = q11EdgeS003G013082P05LogH6 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P05LogH5_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 5 1 = q11EdgeS003G013082P05LogH5 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29294009915084730807489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5617744629213996633044161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH6)) = q11EdgeS003G013082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 5 0 q11EdgeS003G013082P05LogH6 q11EdgeS003G013082P05LogH5 q11EdgeS003G013082P05LogH6_exact hBridge32
theorem q11EdgeS003G013082P05LogH4_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 4 2 = q11EdgeS003G013082P05LogH4 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH4 = N3.frac (62058837010589725540753172) (556156718292185666671371939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61795190921353962963485771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29294009915084730807489 : Int) * (1 : Int) * (61795190921353962963485771 : Int) = (29294009915084730807489 : Int) * 5617744629213996633044161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH5) = N3.frac (29294009915084730807489) (61795190921353962963485771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61795190921353962963485771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556156718292185666671371939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61795190921353962963485771 + (29294009915084730807489 : Int) * 9) * (556156718292185666671371939 : Int) = (62058837010589725540753172 : Int) * 9 * 61795190921353962963485771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH5)) = N3.frac (62058837010589725540753172) (556156718292185666671371939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556156718292185666671371939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556156718292185666671371939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62058837010589725540753172 : Int) * 556156718292185666671371939 = (62058837010589725540753172 : Int) * 556156718292185666671371939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH5)) = q11EdgeS003G013082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 4 1 q11EdgeS003G013082P05LogH5 q11EdgeS003G013082P05LogH4 q11EdgeS003G013082P05LogH5_exact hBridge32
theorem q11EdgeS003G013082P05LogH3_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 3 3 = q11EdgeS003G013082P05LogH3 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH3 = N3.frac (348563564721572849500091056859730526849626825548215) (2430047213367828247490345765183911698070876766931917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P05LogH4 = N3.frac (62058837010589725540753172) (556156718292185666671371939) := rfl
  have hInt19 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556156718292185666671371939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347149601909689749641477966454844528295839538133131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29294009915084730807489 : Int) * (62058837010589725540753172 : Int) * (347149601909689749641477966454844528295839538133131 : Int) = (201994687411871408373298629269428364826755345012 : Int) * 5617744629213996633044161 * 556156718292185666671371939 := rfl
  have hBridge23 : ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH4) = N3.frac (201994687411871408373298629269428364826755345012) (347149601909689749641477966454844528295839538133131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347149601909689749641477966454844528295839538133131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2430047213367828247490345765183911698070876766931917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347149601909689749641477966454844528295839538133131 + (201994687411871408373298629269428364826755345012 : Int) * 7) * (2430047213367828247490345765183911698070876766931917 : Int) = (348563564721572849500091056859730526849626825548215 : Int) * 7 * 347149601909689749641477966454844528295839538133131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH4)) = N3.frac (348563564721572849500091056859730526849626825548215) (2430047213367828247490345765183911698070876766931917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2430047213367828247490345765183911698070876766931917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2430047213367828247490345765183911698070876766931917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348563564721572849500091056859730526849626825548215 : Int) * 2430047213367828247490345765183911698070876766931917 = (348563564721572849500091056859730526849626825548215 : Int) * 2430047213367828247490345765183911698070876766931917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH4)) = q11EdgeS003G013082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 3 2 q11EdgeS003G013082P05LogH4 q11EdgeS003G013082P05LogH3 q11EdgeS003G013082P05LogH4_exact hBridge32
theorem q11EdgeS003G013082P05LogH2_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 2 4 = q11EdgeS003G013082P05LogH2 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH2 = N3.frac (13702438804238511227232186669159816777055463978854459972387450672100204297312) (68256923408167780302662169010947882480202622536227142417018284835699706933185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P05LogH3 = N3.frac (348563564721572849500091056859730526849626825548215) (2430047213367828247490345765183911698070876766931917) := rfl
  have hInt19 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2430047213367828247490345765183911698070876766931917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13651384681633556060532433802189576496040524507245428483403656967139941386637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29294009915084730807489 : Int) * (348563564721572849500091056859730526849626825548215 : Int) * (13651384681633556060532433802189576496040524507245428483403656967139941386637 : Int) = (10210824520991033339950573394048056202987894321806297796758740992052582135 : Int) * 5617744629213996633044161 * 2430047213367828247490345765183911698070876766931917 := rfl
  have hBridge23 : ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH3) = N3.frac (10210824520991033339950573394048056202987894321806297796758740992052582135) (13651384681633556060532433802189576496040524507245428483403656967139941386637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13651384681633556060532433802189576496040524507245428483403656967139941386637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68256923408167780302662169010947882480202622536227142417018284835699706933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13651384681633556060532433802189576496040524507245428483403656967139941386637 + (10210824520991033339950573394048056202987894321806297796758740992052582135 : Int) * 5) * (68256923408167780302662169010947882480202622536227142417018284835699706933185 : Int) = (13702438804238511227232186669159816777055463978854459972387450672100204297312 : Int) * 5 * 13651384681633556060532433802189576496040524507245428483403656967139941386637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH3)) = N3.frac (13702438804238511227232186669159816777055463978854459972387450672100204297312) (68256923408167780302662169010947882480202622536227142417018284835699706933185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68256923408167780302662169010947882480202622536227142417018284835699706933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68256923408167780302662169010947882480202622536227142417018284835699706933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13702438804238511227232186669159816777055463978854459972387450672100204297312 : Int) * 68256923408167780302662169010947882480202622536227142417018284835699706933185 = (13702438804238511227232186669159816777055463978854459972387450672100204297312 : Int) * 68256923408167780302662169010947882480202622536227142417018284835699706933185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH3)) = q11EdgeS003G013082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 2 3 q11EdgeS003G013082P05LogH3 q11EdgeS003G013082P05LogH2 q11EdgeS003G013082P05LogH3_exact hBridge32
theorem q11EdgeS003G013082P05LogH1_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 1 5 = q11EdgeS003G013082P05LogH1 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH1 = N3.frac (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489) (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P05LogH2 = N3.frac (13702438804238511227232186669159816777055463978854459972387450672100204297312) (68256923408167780302662169010947882480202622536227142417018284835699706933185) := rfl
  have hInt19 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68256923408167780302662169010947882480202622536227142417018284835699706933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383449964882905674317433478041224231452847132619539907055953304844819897771326735572782680723981382785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29294009915084730807489 : Int) * (13702438804238511227232186669159816777055463978854459972387450672100204297312 : Int) * (383449964882905674317433478041224231452847132619539907055953304844819897771326735572782680723981382785 : Int) = (401399378192204710619830230945533072929615198870199099723756497424746215897600541922113113592169568 : Int) * 5617744629213996633044161 * 68256923408167780302662169010947882480202622536227142417018284835699706933185 := rfl
  have hBridge23 : ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH2) = N3.frac (401399378192204710619830230945533072929615198870199099723756497424746215897600541922113113592169568) (383449964882905674317433478041224231452847132619539907055953304844819897771326735572782680723981382785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383449964882905674317433478041224231452847132619539907055953304844819897771326735572782680723981382785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 383449964882905674317433478041224231452847132619539907055953304844819897771326735572782680723981382785 + (401399378192204710619830230945533072929615198870199099723756497424746215897600541922113113592169568 : Int) * 3) * (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 : Int) = (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489 : Int) * 3 * 383449964882905674317433478041224231452847132619539907055953304844819897771326735572782680723981382785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH2)) = N3.frac (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489) (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489 : Int) * 1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 = (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489 : Int) * 1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH2)) = q11EdgeS003G013082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 1 4 q11EdgeS003G013082P05LogH2 q11EdgeS003G013082P05LogH1 q11EdgeS003G013082P05LogH2_exact hBridge32
theorem q11EdgeS003G013082P05LogH0_exact : hsum (q11EdgeS003G013082P05LogY ^ 2) 0 6 = q11EdgeS003G013082P05LogH0 := by
  have hBridge1 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt2 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge6 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge8 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P05LogH0 = N3.frac (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092) (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P05LogH1 = N3.frac (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489) (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355) := rfl
  have hInt19 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29294009915084730807489 : Int) * (384654163017482288449292968734060830671635978216150504355124574337094136419019537198549020064757891489 : Int) * (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) = (3756020955104248178002318305319809060926669153138496900784729602568718166981963436779198988545017248914165570884049336853707 : Int) * 5617744629213996633044161 * 1150349894648717022952300434123672694358541397858619721167859914534459693313980206718348042171944148355 := rfl
  have hBridge23 : ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH1) = N3.frac (3756020955104248178002318305319809060926669153138496900784729602568718166981963436779198988545017248914165570884049336853707) (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 + (3756020955104248178002318305319809060926669153138496900784729602568718166981963436779198988545017248914165570884049336853707 : Int) * 1) * (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) = (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092 : Int) * 1 * 2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH1)) = N3.frac (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092) (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092 : Int) * 2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 = (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092 : Int) * 2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P05LogY ^ 2) * q11EdgeS003G013082P05LogH1)) = q11EdgeS003G013082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 0 5 q11EdgeS003G013082P05LogH1 q11EdgeS003G013082P05LogH0 q11EdgeS003G013082P05LogH1_exact hBridge32
theorem q11EdgeS003G013082P05LogP0_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P05LogP0 := by
  have hBridge1 : q11EdgeS003G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P05LogP1_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P05LogP1 := by
  have hBridge1 : q11EdgeS003G013082P05LogP1 = N3.frac (29294009915084730807489) (5617744629213996633044161) := rfl
  have hBridge2 : q11EdgeS003G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt4 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge8 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge10 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29294009915084730807489 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 1 * 5617744629213996633044161 := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogP0 * (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29294009915084730807489 : Int) * 5617744629213996633044161 = (29294009915084730807489 : Int) * 5617744629213996633044161 := rfl
  have hBridge19 : (q11EdgeS003G013082P05LogP0 * (q11EdgeS003G013082P05LogY ^ 2)) = q11EdgeS003G013082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 0 q11EdgeS003G013082P05LogP0 q11EdgeS003G013082P05LogP1 q11EdgeS003G013082P05LogP0_exact hBridge19
theorem q11EdgeS003G013082P05LogP2_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P05LogP2 := by
  have hBridge1 : q11EdgeS003G013082P05LogP2 = N3.frac (858139016905082517454384623816607737978485121) (31559054719062704512861633314076775299621776193921) := rfl
  have hBridge2 : q11EdgeS003G013082P05LogP1 = N3.frac (29294009915084730807489) (5617744629213996633044161) := rfl
  have hBridge3 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt4 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge8 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge10 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge9.trans hBridge8
  have hInt11 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31559054719062704512861633314076775299621776193921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29294009915084730807489 : Int) * (29294009915084730807489 : Int) * (31559054719062704512861633314076775299621776193921 : Int) = (858139016905082517454384623816607737978485121 : Int) * 5617744629213996633044161 * 5617744629213996633044161 := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogP1 * (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (858139016905082517454384623816607737978485121) (31559054719062704512861633314076775299621776193921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31559054719062704512861633314076775299621776193921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31559054719062704512861633314076775299621776193921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (858139016905082517454384623816607737978485121 : Int) * 31559054719062704512861633314076775299621776193921 = (858139016905082517454384623816607737978485121 : Int) * 31559054719062704512861633314076775299621776193921 := rfl
  have hBridge19 : (q11EdgeS003G013082P05LogP1 * (q11EdgeS003G013082P05LogY ^ 2)) = q11EdgeS003G013082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 1 q11EdgeS003G013082P05LogP1 q11EdgeS003G013082P05LogP2 q11EdgeS003G013082P05LogP1_exact hBridge19
theorem q11EdgeS003G013082P05LogP3_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P05LogP3 := by
  have hBridge1 : q11EdgeS003G013082P05LogP3 = N3.frac (25138332869738550692042087993679339163907031865941657491811301871169) (177290710151085143643278361067397097351175642951239330953294246326492745281) := rfl
  have hBridge2 : q11EdgeS003G013082P05LogP2 = N3.frac (858139016905082517454384623816607737978485121) (31559054719062704512861633314076775299621776193921) := rfl
  have hBridge3 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt4 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge8 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge10 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge9.trans hBridge8
  have hInt11 : (31559054719062704512861633314076775299621776193921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177290710151085143643278361067397097351175642951239330953294246326492745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (858139016905082517454384623816607737978485121 : Int) * (29294009915084730807489 : Int) * (177290710151085143643278361067397097351175642951239330953294246326492745281 : Int) = (25138332869738550692042087993679339163907031865941657491811301871169 : Int) * 31559054719062704512861633314076775299621776193921 * 5617744629213996633044161 := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogP2 * (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (25138332869738550692042087993679339163907031865941657491811301871169) (177290710151085143643278361067397097351175642951239330953294246326492745281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177290710151085143643278361067397097351175642951239330953294246326492745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177290710151085143643278361067397097351175642951239330953294246326492745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25138332869738550692042087993679339163907031865941657491811301871169 : Int) * 177290710151085143643278361067397097351175642951239330953294246326492745281 = (25138332869738550692042087993679339163907031865941657491811301871169 : Int) * 177290710151085143643278361067397097351175642951239330953294246326492745281 := rfl
  have hBridge19 : (q11EdgeS003G013082P05LogP2 * (q11EdgeS003G013082P05LogY ^ 2)) = q11EdgeS003G013082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 2 q11EdgeS003G013082P05LogP2 q11EdgeS003G013082P05LogP3 q11EdgeS003G013082P05LogP2_exact hBridge19
theorem q11EdgeS003G013082P05LogP4_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P05LogP4 := by
  have hBridge1 : q11EdgeS003G013082P05LogP4 = N3.frac (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641) (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241) := rfl
  have hBridge2 : q11EdgeS003G013082P05LogP3 = N3.frac (25138332869738550692042087993679339163907031865941657491811301871169) (177290710151085143643278361067397097351175642951239330953294246326492745281) := rfl
  have hBridge3 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt4 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge8 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge10 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge9.trans hBridge8
  have hInt11 : (177290710151085143643278361067397097351175642951239330953294246326492745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25138332869738550692042087993679339163907031865941657491811301871169 : Int) * (29294009915084730807489 : Int) * (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 : Int) = (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641 : Int) * 177290710151085143643278361067397097351175642951239330953294246326492745281 * 5617744629213996633044161 := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogP3 * (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641) (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641 : Int) * 995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 = (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641 : Int) * 995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 := rfl
  have hBridge19 : (q11EdgeS003G013082P05LogP3 * (q11EdgeS003G013082P05LogY ^ 2)) = q11EdgeS003G013082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 3 q11EdgeS003G013082P05LogP3 q11EdgeS003G013082P05LogP4 q11EdgeS003G013082P05LogP3_exact hBridge19
theorem q11EdgeS003G013082P05LogP5_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P05LogP5 := by
  have hBridge1 : q11EdgeS003G013082P05LogP5 = N3.frac (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449) (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801) := rfl
  have hBridge2 : q11EdgeS003G013082P05LogP4 = N3.frac (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641) (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241) := rfl
  have hBridge3 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt4 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge8 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge10 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge9.trans hBridge8
  have hInt11 : (995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (736402572334821498673391255336594304680218443954609610310780799359726976653395486018384641 : Int) * (29294009915084730807489 : Int) * (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 : Int) = (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449 : Int) * 995973934760793959266060981925257744033369175635168589755722869726804929276173339150084884997354241 * 5617744629213996633044161 := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogP4 * (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449) (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449 : Int) * 5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 = (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449 : Int) * 5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 := rfl
  have hBridge19 : (q11EdgeS003G013082P05LogP4 * (q11EdgeS003G013082P05LogY ^ 2)) = q11EdgeS003G013082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 4 q11EdgeS003G013082P05LogP4 q11EdgeS003G013082P05LogP5 q11EdgeS003G013082P05LogP4_exact hBridge19
theorem q11EdgeS003G013082P05LogP6_exact : (q11EdgeS003G013082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P05LogP6 := by
  have hBridge1 : q11EdgeS003G013082P05LogP6 = N3.frac (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561) (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961) := rfl
  have hBridge2 : q11EdgeS003G013082P05LogP5 = N3.frac (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449) (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801) := rfl
  have hBridge3 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hInt4 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge8 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge10 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge9.trans hBridge8
  have hInt11 : (5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21572184255470161666484388938159763806977551017498959135079484130580859783149367446757222396141720855131325376449 : Int) * (29294009915084730807489 : Int) * (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 : Int) = (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561 : Int) * 5595127222839581733081113635819730394323944017101744159075885904180532755466783996046294441772219804471954509088638713636801 * 5617744629213996633044161 := rfl
  have hBridge15 : (q11EdgeS003G013082P05LogP5 * (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561) (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561 : Int) * 31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 = (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561 : Int) * 31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 := rfl
  have hBridge19 : (q11EdgeS003G013082P05LogP5 * (q11EdgeS003G013082P05LogY ^ 2)) = q11EdgeS003G013082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05LogY ^ 2) 5 q11EdgeS003G013082P05LogP5 q11EdgeS003G013082P05LogP6 q11EdgeS003G013082P05LogP5_exact hBridge19
def q11EdgeS003G013082P05LogPositive : QI := ⟨((921195784367 : Rat) / 1099511627776), ((921195784369 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P05LogPositive_exact : logPos q11EdgeS003G013082P05LogArgument q11EdgeS003G013082P05LogK = q11EdgeS003G013082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P05LogArgument q11EdgeS003G013082P05LogK q11EdgeS003G013082P05LogDown q11EdgeS003G013082P05LogUp q11EdgeS003G013082P05LogY q11EdgeS003G013082P05LogH0 q11EdgeS003G013082P05LogP6 q11EdgeS003G013082P05LogPositive
    q11EdgeS003G013082P05LogDown_exact q11EdgeS003G013082P05LogUp_exact q11EdgeS003G013082P05LogY_exact q11EdgeS003G013082P05LogH0_exact q11EdgeS003G013082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P05LogDown = N3.frac (1270666557343) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P05LogUp = N3.frac (39708329917) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G013082P05LogY = N3.frac (171154929567) (2370178185119) := rfl
  have hBridge7 : q11EdgeS003G013082P05LogH0 = N3.frac (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092) (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385) := rfl
  have hBridge8 : q11EdgeS003G013082P05LogP6 = N3.frac (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561) (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1270666557343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270666557342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2370178185119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370178185118 rfl
  have hInt15 : (0 : Int) * 2370178185119 ≤ (171154929567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171154929567 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G013082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171154929567 : Int) * (2157880001748343215414231068095916010875645115737309998145000802712073829021693801914602559070849641970616651570009954087022092 : Int) * (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) = (369331799713275519893165027189419685641768645779706856006552513041343458786712003181734250746569227434328060083022433661253169945032994164 : Int) * 2370178185119 * 2154123980793238967236228749790596201814718446584171501244216073109505110854711838477823360082304624721702485999125904750168385 := rfl
  have hBridge21 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0) = N3.frac (369331799713275519893165027189419685641768645779706856006552513041343458786712003181734250746569227434328060083022433661253169945032994164) (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (369331799713275519893165027189419685641768645779706856006552513041343458786712003181734250746569227434328060083022433661253169945032994164 : Int) * (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) = (738663599426551039786330054378839371283537291559413712013105026082686917573424006363468501493138454868656120166044867322506339890065988328 : Int) * 1 * 5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) = N3.frac (738663599426551039786330054378839371283537291559413712013105026082686917573424006363468501493138454868656120166044867322506339890065988328) (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74499431010857217011300240328766927576007608296742683439913402237691161718226767842457201591156645274028756232898546289684061207892093560633373160872532100291359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171154929567 : Int) * (631935779469777637435914091810515038998201541762087572035406612811053158913383997279318438809698938143547167650925422280120320673426561 : Int) * (74499431010857217011300240328766927576007608296742683439913402237691161718226767842457201591156645274028756232898546289684061207892093560633373160872532100291359 : Int) = (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * 2370178185119 * 31431995905876084796764335352260434237811794146794528841064687001835882632177841012922848461124802018695022624501051425114030440839418973123947768961 := rfl
  have hBridge31 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) = N3.frac (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087) (74499431010857217011300240328766927576007608296742683439913402237691161718226767842457201591156645274028756232898546289684061207892093560633373160872532100291359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2370178185119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (171154929567 : Int) * (171154929567 : Int) * (5617744629213996633044161 : Int) = (29294009915084730807489 : Int) * 2370178185119 * 2370178185119 := rfl
  have hBridge36 : (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) = N3.frac (29294009915084730807489) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G013082P05LogY ^ 2) = (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogY) := pow_two q11EdgeS003G013082P05LogY
  have hBridge38 : (q11EdgeS003G013082P05LogY ^ 2) = N3.frac (29294009915084730807489) (5617744629213996633044161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5617744629213996633044161 - (29294009915084730807489 : Int) * 1) * (5617744629213996633044161 : Int) = (5588450619298911902236672 : Int) * 1 * 5617744629213996633044161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2)) = N3.frac (5588450619298911902236672) (5617744629213996633044161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74499431010857217011300240328766927576007608296742683439913402237691161718226767842457201591156645274028756232898546289684061207892093560633373160872532100291359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5617744629213996633044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74110950007404133818830905318610948526438836708966108890955195632185763357956736007460542368749150366823819149374530606459444692590391962610359880579547941306368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5588450619298911902236672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * 5617744629213996633044161 * (74110950007404133818830905318610948526438836708966108890955195632185763357956736007460542368749150366823819149374530606459444692590391962610359880579547941306368 : Int) = (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * 74499431010857217011300240328766927576007608296742683439913402237691161718226767842457201591156645274028756232898546289684061207892093560633373160872532100291359 * (5588450619298911902236672 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))) = N3.frac (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087) (74110950007404133818830905318610948526438836708966108890955195632185763357956736007460542368749150366823819149374530606459444692590391962610359880579547941306368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74110950007404133818830905318610948526438836708966108890955195632185763357956736007460542368749150366823819149374530606459444692590391962610359880579547941306368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * (37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 : Int) = (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * 1 * 74110950007404133818830905318610948526438836708966108890955195632185763357956736007460542368749150366823819149374530606459444692590391962610359880579547941306368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2)))) = N3.frac (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087) (37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G013082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G013082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G013082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((39708329917 : Int) * 1099511627776 - (1270666557343 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G013082P05LogUp - q11EdgeS003G013082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270666557343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1270666557343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1270666557343 : Int) = (1 : Int) * 1099511627776 * (1270666557343 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G013082P05LogUp - q11EdgeS003G013082P05LogDown) / q11EdgeS003G013082P05LogDown) = N3.frac (1) (1270666557343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((738663599426551039786330054378839371283537291559413712013105026082686917573424006363468501493138454868656120166044867322506339890065988328 : Int) * 37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 - (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * 5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815) * (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) = (2063992524834394631287620629509995320614292571371683262876946192877861838676858592913740507811338383781148973767679866612332806039980227727983124367380235441583713 : Int) * 5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 * 37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) = N3.frac (2063992524834394631287620629509995320614292571371683262876946192877861838676858592913740507811338383781148973767679866612332806039980227727983124367380235441583713) (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G013082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2063992524834394631287620629509995320614292571371683262876946192877861838676858592913740507811338383781148973767679866612332806039980227727983124367380235441583713 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840) * (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 : Int) = (1139896227239394859643249793109800147658869910118439154994408414364871478092145810907321327957035904466757395710056348989856591078894922420048836072209239411499318650237204561553 : Int) * 14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogK : Rat) * L2.lo)) = N3.frac (1139896227239394859643249793109800147658869910118439154994408414364871478092145810907321327957035904466757395710056348989856591078894922420048836072209239411499318650237204561553) (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((738663599426551039786330054378839371283537291559413712013105026082686917573424006363468501493138454868656120166044867322506339890065988328 : Int) * 37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 + (108158923826017036140495538860091473009731443119960907462606057645881843292913096307966667020238421074433505214836481492723726029145777056502029087 : Int) * 5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815) * (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) = (2063992524834477913658966662627823502179214841805900756088148562776608045341245921933076050895495518114754557351907180411348230130729624997025566615713742003980703 : Int) * 5105657667317834749349634561524605656910184022026842553691257702558575842593875812213091243129339205889785178717278744341132963868951262815 * 37055475003702066909415452659305474263219418354483054445477597816092881678978368003730271184374575183411909574687265303229722346295195981305179940289773970653184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) = N3.frac (2063992524834477913658966662627823502179214841805900756088148562776608045341245921933076050895495518114754557351907180411348230130729624997025566615713742003980703) (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270666557343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2063992524834477913658966662627823502179214841805900756088148562776608045341245921933076050895495518114754557351907180411348230130729624997025566615713742003980703 : Int) * 1270666557343 + (1 : Int) * 14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840) * (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) = (2063992524845705373604285957750249889487400176178112384521529443366557524209007677462433537192245938222174459604649446227953018578504913904496770611161204863879583 : Int) * 14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 * 1270666557343 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogUp - q11EdgeS003G013082P05LogDown) / q11EdgeS003G013082P05LogDown)) = N3.frac (2063992524845705373604285957750249889487400176178112384521529443366557524209007677462433537192245938222174459604649446227953018578504913904496770611161204863879583) (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G013082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2063992524845705373604285957750249889487400176178112384521529443366557524209007677462433537192245938222174459604649446227953018578504913904496770611161204863879583 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840) * (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 : Int) = (1139896227240473536089299644156999384016867094307306888876923628002716675912204438961738822619064620184307829845775056175719494456883669379568898456538522160207887631122859295087 : Int) * 14266357876425295760124949273832607591339476066475975961508875159195759446406671681436154405984211445613585186254597141743443103323650452802494277011562978701475840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogUp - q11EdgeS003G013082P05LogDown) / q11EdgeS003G013082P05LogDown)) + ((q11EdgeS003G013082P05LogK : Rat) * L2.hi)) = N3.frac (1139896227240473536089299644156999384016867094307306888876923628002716675912204438961738822619064620184307829845775056175719494456883669379568898456538522160207887631122859295087) (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (921195784367 : Int) * 1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 ≤ (1139896227239394859643249793109800147658869910118439154994408414364871478092145810907321327957035904466757395710056348989856591078894922420048836072209239411499318650237204561553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1066770077680435887201878836732393419664690302856958787377272454922346194453185686496719708296961297951118297217059288540805083531515164959557875050801060109223995989031416496128 rfl
  have hInt114 : (1139896227239394859643249793109800147658869910118439154994408414364871478092145810907321327957035904466757395710056348989856591078894922420048836072209239411499318650237204561553 : Int) * 1099511627776 < ((921195784367 : Int)+1) * 1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293775831860245547441384910848383518901467616690692118375755953051492558904384168376570773841120390511480998041901162751561240256522178332916325866591954674776004010968583503871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogK : Rat) * L2.lo))) = N3.frac (921195784367) 1099511627776 := root129_rdn_cert (921195784367 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((921195784369 : Int)-1) * 1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 < (1139896227240473536089299644156999384016867094307306888876923628002716675912204438961738822619064620184307829845775056175719494456883669379568898456538522160207887631122859295087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892241463179656822706985662917262343824984682837998773655812059185896316961535294962413423217513297428070443540527905554254938215952393590041063148522287338391662184519289536511 rfl
  have hInt118 : (1139896227240473536089299644156999384016867094307306888876923628002716675912204438961738822619064620184307829845775056175719494456883669379568898456538522160207887631122859295087 : Int) * 1099511627776 ≤ (921195784369 : Int) * 1360545909540681434643263747580776938566157919547650905753028407973838753357569854873290482138081688462599295258960451292366323788037343292474200917393014784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468304446361024611936278084663514594741173236709652132097216348787942436396034559910877058920568391034528851718432545738111385572084949702433137768870727445608337815480710463488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogUp - q11EdgeS003G013082P05LogDown) / q11EdgeS003G013082P05LogDown)) + ((q11EdgeS003G013082P05LogK : Rat) * L2.hi))) = N3.frac (921195784369) 1099511627776 := root129_rup_cert (921195784369 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G013082P05LogPositive.lo = N3.frac (921195784367) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G013082P05LogPositive.hi = N3.frac (921195784369) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (921195784367 : Int) * 1099511627776 = (921195784367 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogK : Rat) * L2.lo))) = q11EdgeS003G013082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (921195784369 : Int) * 1099511627776 = (921195784369 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P05LogY * q11EdgeS003G013082P05LogP6) / ((1 : Rat) - (q11EdgeS003G013082P05LogY ^ 2))))) + ((q11EdgeS003G013082P05LogUp - q11EdgeS003G013082P05LogDown) / q11EdgeS003G013082P05LogDown)) + ((q11EdgeS003G013082P05LogK : Rat) * L2.hi))) = q11EdgeS003G013082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G013082P05LogValue : QI := ⟨((921195784367 : Rat) / 1099511627776), ((921195784369 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P05LogValue_exact : logI q11EdgeS003G013082P05LogArgument = q11EdgeS003G013082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P05LogArgument q11EdgeS003G013082P05LogK q11EdgeS003G013082P05LogPositive q11EdgeS003G013082P05LogValue q11EdgeS003G013082P05LogK_exact q11EdgeS003G013082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P05LogArgument = N3.frac (927137287529810868330288056955746565590249) (401127354101157395265194067131907006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (401127354101157395265194067131907006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401127354101157395265194067131907006249999 rfl
  have hInt7 : (0 : Int) * 401127354101157395265194067131907006250000 < (927137287529810868330288056955746565590249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 927137287529810868330288056955746565590248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P05LogPositive.lo = N3.frac (921195784367) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082P05LogPositive.hi = N3.frac (921195784369) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082P05LogValue.lo = N3.frac (921195784367) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082P05LogValue.hi = N3.frac (921195784369) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (921195784367 : Int) * 1099511627776 = (921195784367 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082P05LogPositive.lo = q11EdgeS003G013082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (921195784369 : Int) * 1099511627776 = (921195784369 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082P05LogPositive.hi = q11EdgeS003G013082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P05AtanMagnitude : Rat := ((948568520236549520557 : Rat) / 165393621237500000000)
def q11EdgeS003G013082P05AtanReduced : Rat := ((165393621237500000000 : Rat) / 948568520236549520557)
def q11EdgeS003G013082P05AtanRatio : Rat := ((-286994035286549520557 : Rat) / 3959667702183698082228)
def q11EdgeS003G013082P05AtanDown : Rat := ((-39845929335 : Rat) / 549755813888)
def q11EdgeS003G013082P05AtanUp : Rat := ((-79691858669 : Rat) / 1099511627776)
def q11EdgeS003G013082P05AtanIndex : Nat := 1
theorem q11EdgeS003G013082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P05AtanArgument = q11EdgeS003G013082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P05AtanArgument = N3.frac (948568520236549520557) (165393621237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt5 : (0 : Int) * 165393621237500000000 ≤ (948568520236549520557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948568520236549520557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P05AtanMagnitude = N3.frac (948568520236549520557) (165393621237500000000) := rfl
  have hInt8 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (948568520236549520557 : Int) * 165393621237500000000 = (948568520236549520557 : Int) * 165393621237500000000 := rfl
  have hBridge11 : q11EdgeS003G013082P05AtanArgument = q11EdgeS003G013082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P05AtanMagnitude = q11EdgeS003G013082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P05AtanMagnitude = N3.frac (948568520236549520557) (165393621237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt5 : (1 : Int) * 165393621237500000000 < (948568520236549520557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783174898999049520556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (165393621237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 165393621237500000000 * (948568520236549520557 : Int) = (165393621237500000000 : Int) * 1 * (948568520236549520557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P05AtanMagnitude) = N3.frac (165393621237500000000) (948568520236549520557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P05AtanReduced = N3.frac (165393621237500000000) (948568520236549520557) := rfl
  have hInt14 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (165393621237500000000 : Int) * 948568520236549520557 = (165393621237500000000 : Int) * 948568520236549520557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P05AtanMagnitude) = q11EdgeS003G013082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P05AtanIndex_exact : atIdx q11EdgeS003G013082P05AtanReduced = q11EdgeS003G013082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P05AtanReduced = N3.frac (165393621237500000000) (948568520236549520557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (948568520236549520557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948568520236549520556 rfl
  have hInt12 : (1 : Int) * 948568520236549520557 ≤ (165393621237500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374580449663450479443 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (948568520236549520557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948568520236549520556 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (165393621237500000000 : Int) * 8 < (3 : Int) * 948568520236549520557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522556590809648561670 rfl
  have hBridge25 : q11EdgeS003G013082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P05AtanIndex]
theorem q11EdgeS003G013082P05AtanRatio_exact : (q11EdgeS003G013082P05AtanReduced - (q11EdgeS003G013082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P05AtanReduced * ((q11EdgeS003G013082P05AtanIndex : Rat) / 4)) = q11EdgeS003G013082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P05AtanReduced = N3.frac (165393621237500000000) (948568520236549520557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3794274080946198082228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((165393621237500000000 : Int) * 4 - (1 : Int) * 948568520236549520557) * (3794274080946198082228 : Int) = (-286994035286549520557 : Int) * 948568520236549520557 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P05AtanReduced - ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-286994035286549520557) (3794274080946198082228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165393621237500000000 : Int) * (1 : Int) * (948568520236549520557 : Int) = (41348405309375000000 : Int) * 948568520236549520557 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P05AtanReduced * ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (41348405309375000000) (948568520236549520557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 948568520236549520557 + (41348405309375000000 : Int) * 1) * (948568520236549520557 : Int) = (989916925545924520557 : Int) * 1 * 948568520236549520557 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P05AtanReduced * ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (989916925545924520557) (948568520236549520557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3794274080946198082228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (948568520236549520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3959667702183698082228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (989916925545924520557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-286994035286549520557 : Int) * 948568520236549520557 * (3959667702183698082228 : Int) = (-286994035286549520557 : Int) * 3794274080946198082228 * (989916925545924520557 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P05AtanReduced - ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P05AtanReduced * ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-286994035286549520557) (3959667702183698082228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P05AtanRatio = N3.frac (-286994035286549520557) (3959667702183698082228) := rfl
  have hInt35 : (3959667702183698082228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3959667702183698082228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-286994035286549520557 : Int) * 3959667702183698082228 = (-286994035286549520557 : Int) * 3959667702183698082228 := rfl
  have hBridge38 : ((q11EdgeS003G013082P05AtanReduced - ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P05AtanReduced * ((q11EdgeS003G013082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P05AtanDown_exact : rdn q11EdgeS003G013082P05AtanRatio = q11EdgeS003G013082P05AtanDown := by
  have hBridge1 : q11EdgeS003G013082P05AtanRatio = N3.frac (-286994035286549520557) (3959667702183698082228) := rfl
  have hInt2 : 0 < (3959667702183698082228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79691858670 : Int) * 3959667702183698082228 ≤ (-286994035286549520557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2670072000804370525528 rfl
  have hInt4 : (-286994035286549520557 : Int) * 1099511627776 < ((-79691858670 : Int)+1) * 3959667702183698082228 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289595701379327556699 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P05AtanRatio) = N3.frac (-79691858670) 1099511627776 := root129_rdn_cert (-79691858670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79691858670 : Int) * 549755813888 = (-39845929335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P05AtanRatio) = q11EdgeS003G013082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P05AtanUp_exact : rup q11EdgeS003G013082P05AtanRatio = q11EdgeS003G013082P05AtanUp := by
  have hBridge1 : q11EdgeS003G013082P05AtanRatio = N3.frac (-286994035286549520557) (3959667702183698082228) := rfl
  have hInt2 : 0 < (3959667702183698082228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79691858669 : Int)-1) * 3959667702183698082228 < (-286994035286549520557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2670072000804370525527 rfl
  have hInt4 : (-286994035286549520557 : Int) * 1099511627776 ≤ (-79691858669 : Int) * 3959667702183698082228 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1289595701379327556700 rfl
  have hBridge5 : (rup q11EdgeS003G013082P05AtanRatio) = N3.frac (-79691858669) 1099511627776 := root129_rup_cert (-79691858669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P05AtanUp = N3.frac (-79691858669) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79691858669 : Int) * 1099511627776 = (-79691858669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P05AtanRatio) = q11EdgeS003G013082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P05AtanH0 : Rat := ((193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G013082P05AtanH1 : Rat := ((640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G013082P05AtanH2 : Rat := ((2117793870169249624432456406146467981028041890075076781748395350468993293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G013082P05AtanH3 : Rat := ((1000694618132823214042451521808306850747261786471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G013082P05AtanH4 : Rat := ((3310256721179101908561959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P05AtanP1 : Rat := ((1587698084569813542225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082P05AtanP2 : Rat := ((2520785207746654794780458666703001857950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082P05AtanP3 : Rat := ((4002245845951283323496851304773684241000885629822101910402640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082P05AtanP4 : Rat := ((6354358063594345572393895421968389938665306426100059684090044175014530730524937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082P05AtanP5 : Rat := ((10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082P05AtanP6 : Rat := ((16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082P05AtanH6_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 6 0 = q11EdgeS003G013082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P05AtanH5_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 5 1 = q11EdgeS003G013082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1587698084569813542225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH6)) = q11EdgeS003G013082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P05AtanDown ^ 2) 5 0 q11EdgeS003G013082P05AtanH6 q11EdgeS003G013082P05AtanH5 q11EdgeS003G013082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da3a028403f25f1b : q11EdgeS003G013082P05AtanH4 = N3.frac (3310256721179101908561959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanH4_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 4 2 = q11EdgeS003G013082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH4 = N3.frac (3310256721179101908561959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da3a028403f25f1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1587698084569813542225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1587698084569813542225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH5) = N3.frac (-1587698084569813542225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1587698084569813542225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310256721179101908561959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH5)) = N3.frac (3310256721179101908561959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310256721179101908561959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310256721179101908561959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH5)) = q11EdgeS003G013082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P05AtanDown ^ 2) 4 1 q11EdgeS003G013082P05AtanH5 q11EdgeS003G013082P05AtanH4 q11EdgeS003G013082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d56b47cc4cbba54 : q11EdgeS003G013082P05AtanH3 = N3.frac (1000694618132823214042451521808306850747261786471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanH3_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 3 3 = q11EdgeS003G013082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH3 = N3.frac (1000694618132823214042451521808306850747261786471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d56b47cc4cbba54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P05AtanH4 = N3.frac (3310256721179101908561959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da3a028403f25f1b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1587698084569813542225 : Int) * (3310256721179101908561959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-583965361738934603225971526305389323741690975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH4) = N3.frac (-583965361738934603225971526305389323741690975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-583965361738934603225971526305389323741690975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000694618132823214042451521808306850747261786471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH4)) = N3.frac (1000694618132823214042451521808306850747261786471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000694618132823214042451521808306850747261786471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000694618132823214042451521808306850747261786471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH4)) = q11EdgeS003G013082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P05AtanDown ^ 2) 3 2 q11EdgeS003G013082P05AtanH4 q11EdgeS003G013082P05AtanH3 q11EdgeS003G013082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3060782dd39268c : q11EdgeS003G013082P05AtanH2 = N3.frac (2117793870169249624432456406146467981028041890075076781748395350468993293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanH2_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 2 4 = q11EdgeS003G013082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH2 = N3.frac (2117793870169249624432456406146467981028041890075076781748395350468993293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3060782dd39268c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P05AtanH3 = N3.frac (1000694618132823214042451521808306850747261786471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d56b47cc4cbba54
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1587698084569813542225 : Int) * (1000694618132823214042451521808306850747261786471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1588800928448804419489679886971171665379934670680455448332422092237975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH3) = N3.frac (-1588800928448804419489679886971171665379934670680455448332422092237975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1588800928448804419489679886971171665379934670680455448332422092237975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117793870169249624432456406146467981028041890075076781748395350468993293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH3)) = N3.frac (2117793870169249624432456406146467981028041890075076781748395350468993293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117793870169249624432456406146467981028041890075076781748395350468993293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117793870169249624432456406146467981028041890075076781748395350468993293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH3)) = q11EdgeS003G013082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P05AtanDown ^ 2) 2 3 q11EdgeS003G013082P05AtanH3 q11EdgeS003G013082P05AtanH2 q11EdgeS003G013082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_311c9d277018d6b3 : q11EdgeS003G013082P05AtanH1 = N3.frac (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanH1_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 1 5 = q11EdgeS003G013082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH1 = N3.frac (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_311c9d277018d6b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P05AtanH2 = N3.frac (2117793870169249624432456406146467981028041890075076781748395350468993293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3060782dd39268c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1587698084569813542225 : Int) * (2117793870169249624432456406146467981028041890075076781748395350468993293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-672483454236282002258532502444076385377956528317214133794835408042207107213081599062819459385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH2) = N3.frac (-672483454236282002258532502444076385377956528317214133794835408042207107213081599062819459385) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-672483454236282002258532502444076385377956528317214133794835408042207107213081599062819459385 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH2)) = N3.frac (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH2)) = q11EdgeS003G013082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P05AtanDown ^ 2) 1 4 q11EdgeS003G013082P05AtanH2 q11EdgeS003G013082P05AtanH1 q11EdgeS003G013082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b00f828a68f8b8a8 : q11EdgeS003G013082P05AtanH0 = N3.frac (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanH0_exact : hsum (-q11EdgeS003G013082P05AtanDown ^ 2) 0 6 = q11EdgeS003G013082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge8 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (-1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P05AtanH0 = N3.frac (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b00f828a68f8b8a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P05AtanH1 = N3.frac (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_311c9d277018d6b3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1587698084569813542225 : Int) * (640447400285377389713602025051478367814210850030135323559249102378650405573319045639405606833237 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-338945703566936778876870203405461351368195303767344703541479839012898439040704010365686214737944613763693479944310775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH1) = N3.frac (-338945703566936778876870203405461351368195303767344703541479839012898439040704010365686214737944613763693479944310775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-338945703566936778876870203405461351368195303767344703541479839012898439040704010365686214737944613763693479944310775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH1)) = N3.frac (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P05AtanDown ^ 2)) * q11EdgeS003G013082P05AtanH1)) = q11EdgeS003G013082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P05AtanDown ^ 2) 0 5 q11EdgeS003G013082P05AtanH1 q11EdgeS003G013082P05AtanH0 q11EdgeS003G013082P05AtanH1_exact hBridge33
theorem q11EdgeS003G013082P05AtanP0_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7acba3cbd8a3f762 : q11EdgeS003G013082P05AtanP1 = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanP1_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP1 = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7acba3cbd8a3f762
  have hBridge2 : q11EdgeS003G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge10 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1587698084569813542225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05AtanP0 * (q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1587698084569813542225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1587698084569813542225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P05AtanP0 * (q11EdgeS003G013082P05AtanDown ^ 2)) = q11EdgeS003G013082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05AtanDown ^ 2) 0 q11EdgeS003G013082P05AtanP0 q11EdgeS003G013082P05AtanP1 q11EdgeS003G013082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3551f6ce8698134 : q11EdgeS003G013082P05AtanP2 = N3.frac (2520785207746654794780458666703001857950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanP2_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP2 = N3.frac (2520785207746654794780458666703001857950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f3551f6ce8698134
  have hBridge2 : q11EdgeS003G013082P05AtanP1 = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7acba3cbd8a3f762
  have hBridge3 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge10 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1587698084569813542225 : Int) * (1587698084569813542225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2520785207746654794780458666703001857950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05AtanP1 * (q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (2520785207746654794780458666703001857950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2520785207746654794780458666703001857950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2520785207746654794780458666703001857950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P05AtanP1 * (q11EdgeS003G013082P05AtanDown ^ 2)) = q11EdgeS003G013082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05AtanDown ^ 2) 1 q11EdgeS003G013082P05AtanP1 q11EdgeS003G013082P05AtanP2 q11EdgeS003G013082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0da7da79b5bebb38 : q11EdgeS003G013082P05AtanP3 = N3.frac (4002245845951283323496851304773684241000885629822101910402640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanP3_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP3 = N3.frac (4002245845951283323496851304773684241000885629822101910402640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0da7da79b5bebb38
  have hBridge2 : q11EdgeS003G013082P05AtanP2 = N3.frac (2520785207746654794780458666703001857950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f3551f6ce8698134
  have hBridge3 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge10 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2520785207746654794780458666703001857950625 : Int) * (1587698084569813542225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4002245845951283323496851304773684241000885629822101910402640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05AtanP2 * (q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (4002245845951283323496851304773684241000885629822101910402640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4002245845951283323496851304773684241000885629822101910402640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4002245845951283323496851304773684241000885629822101910402640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P05AtanP2 * (q11EdgeS003G013082P05AtanDown ^ 2)) = q11EdgeS003G013082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05AtanDown ^ 2) 2 q11EdgeS003G013082P05AtanP2 q11EdgeS003G013082P05AtanP3 q11EdgeS003G013082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ecae55e0328e8433 : q11EdgeS003G013082P05AtanP4 = N3.frac (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanP4_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP4 = N3.frac (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ecae55e0328e8433
  have hBridge2 : q11EdgeS003G013082P05AtanP3 = N3.frac (4002245845951283323496851304773684241000885629822101910402640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0da7da79b5bebb38
  have hBridge3 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge10 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4002245845951283323496851304773684241000885629822101910402640625 : Int) * (1587698084569813542225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05AtanP3 * (q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P05AtanP3 * (q11EdgeS003G013082P05AtanDown ^ 2)) = q11EdgeS003G013082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05AtanDown ^ 2) 3 q11EdgeS003G013082P05AtanP3 q11EdgeS003G013082P05AtanP4 q11EdgeS003G013082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fa5cb6301003884 : q11EdgeS003G013082P05AtanP5 = N3.frac (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanP5_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP5 = N3.frac (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fa5cb6301003884
  have hBridge2 : q11EdgeS003G013082P05AtanP4 = N3.frac (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ecae55e0328e8433
  have hBridge3 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge10 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6354358063594345572393895421968389938665306426100059684090044175014530730524937890625 : Int) * (1587698084569813542225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05AtanP4 * (q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P05AtanP4 * (q11EdgeS003G013082P05AtanDown ^ 2)) = q11EdgeS003G013082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05AtanDown ^ 2) 4 q11EdgeS003G013082P05AtanP4 q11EdgeS003G013082P05AtanP5 q11EdgeS003G013082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f8fa1e0f94af31c9 : q11EdgeS003G013082P05AtanP6 = N3.frac (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanP6_exact : (q11EdgeS003G013082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P05AtanP6 = N3.frac (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8fa1e0f94af31c9
  have hBridge2 : q11EdgeS003G013082P05AtanP5 = N3.frac (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fa5cb6301003884
  have hBridge3 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39845929335 : Int) * (-39845929335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1587698084569813542225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P05AtanDown ^ 2) = (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanDown) := pow_two q11EdgeS003G013082P05AtanDown
  have hBridge10 : (q11EdgeS003G013082P05AtanDown ^ 2) = N3.frac (1587698084569813542225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10088802126239491895306356920842094937541803882922881096086538621021193660235321799570845855655150869140625 : Int) * (1587698084569813542225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P05AtanP5 * (q11EdgeS003G013082P05AtanDown ^ 2)) = N3.frac (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P05AtanP5 * (q11EdgeS003G013082P05AtanDown ^ 2)) = q11EdgeS003G013082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P05AtanDown ^ 2) 5 q11EdgeS003G013082P05AtanP5 q11EdgeS003G013082P05AtanP6 q11EdgeS003G013082P05AtanP5_exact hBridge19
def q11EdgeS003G013082P05AtanSeries : QI := ⟨((-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635 : Rat) / (1001 * 2 ^ 507)), ((-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G013082P05AtanShifted : QI := ⟨((34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033 : Rat) / (477313995361328125 * 2 ^ 507)), ((34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G013082P05AtanPositive : QI := ⟨((279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409 : Rat) / (477313995361328125 * 2 ^ 507)), ((279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G013082P05AtanValue : QI := ⟨((768652343619 : Rat) / 549755813888), ((192163085905 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f34e641873b42e32 : q11EdgeS003G013082P05AtanSeries.lo = N3.frac (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a19bcd6a46b7b00c : q11EdgeS003G013082P05AtanSeries.hi = N3.frac (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanSeries_exact : atser q11EdgeS003G013082P05AtanRatio = q11EdgeS003G013082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P05AtanRatio q11EdgeS003G013082P05AtanDown q11EdgeS003G013082P05AtanUp q11EdgeS003G013082P05AtanH0 q11EdgeS003G013082P05AtanP6 q11EdgeS003G013082P05AtanSeries
    q11EdgeS003G013082P05AtanDown_exact q11EdgeS003G013082P05AtanUp_exact q11EdgeS003G013082P05AtanH0_exact q11EdgeS003G013082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P05AtanDown = N3.frac (-39845929335) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082P05AtanUp = N3.frac (-79691858669) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P05AtanH0 = N3.frac (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b00f828a68f8b8a8
  have hBridge7 : q11EdgeS003G013082P05AtanP6 = N3.frac (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8fa1e0f94af31c9
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-39845929335 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39845929334 rfl
  have hBridge11 : q11EdgeS003G013082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-39845929335 : Int) * (193834140832265056779234239410102267480064759821086376476107710057110018450897549882683817889334919664131369256287678473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-7723501478312871540415130198947407035133928941054754999998194130784274609515009939950056947766448059084880473542830340866358705455 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanH0) = N3.frac (-7723501478312871540415130198947407035133928941054754999998194130784274609515009939950056947766448059084880473542830340866358705455) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P05AtanDown) = N3.frac (39845929335) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39845929335) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (39845929335 : Int) * (16017971811434303483671067971789827887506399741070854040560963330650912454531920616638465828959248761515827603874306972900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) = N3.frac (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) / (13 : Rat)) = N3.frac (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-7723501478312871540415130198947407035133928941054754999998194130784274609515009939950056947766448059084880473542830340866358705455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanH0) - (((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) / (13 : Rat))) = N3.frac (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-7723501478312871540415130198947407035133928941054754999998194130784274609515009939950056947766448059084880473542830340866358705455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (638250972888433201605301700787919255477392333442971547328291368632642497216550309392405934663522422746045934188018007864286724837646484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-30345706153633562844935538654152609861033401670571330543784328379422329541774852781273642194907590944372696563506067203268001554886866115036199926619220885 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanH0) + (((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) / (13 : Rat))) = N3.frac (-30345706153633562844935538654152609861033401670571330543784328379422329541774852781273642194907590944372696563506067203268001554886866115036199926619220885) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79691858669 : Int) * 549755813888 - (-39845929335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G013082P05AtanUp - q11EdgeS003G013082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-30345706153633562844935538654152609861033401670571330543784328379422329541774852781273642194907590944372696563506067203268001554886866115036199926619220885 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanH0) + (((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P05AtanUp - q11EdgeS003G013082P05AtanDown)) = N3.frac (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P05AtanSeries.lo = N3.frac (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f34e641873b42e32
  have hBridge53 : q11EdgeS003G013082P05AtanSeries.hi = N3.frac (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a19bcd6a46b7b00c
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanH0) - (((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) / (13 : Rat))) = q11EdgeS003G013082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P05AtanDown * q11EdgeS003G013082P05AtanH0) + (((-q11EdgeS003G013082P05AtanDown) * q11EdgeS003G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P05AtanUp - q11EdgeS003G013082P05AtanDown)) = q11EdgeS003G013082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5643a49574fb2c06 : q11EdgeS003G013082P05AtanShifted.lo = N3.frac (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edab209c081de5e4 : q11EdgeS003G013082P05AtanShifted.hi = N3.frac (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanShifted_exact : atanS q11EdgeS003G013082P05AtanReduced = q11EdgeS003G013082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P05AtanReduced q11EdgeS003G013082P05AtanRatio q11EdgeS003G013082P05AtanIndex q11EdgeS003G013082P05AtanSeries q11EdgeS003G013082P05AtanShifted
    q11EdgeS003G013082P05AtanIndex_exact q11EdgeS003G013082P05AtanRatio_exact q11EdgeS003G013082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P05AtanSeries.lo = N3.frac (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f34e641873b42e32
  have hBridge9 : q11EdgeS003G013082P05AtanSeries.hi = N3.frac (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a19bcd6a46b7b00c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-30345706153633661135585363472865657077495323010136674062203678597040618098645622208218213543655237374886634745959170094341866509660077215191824924177814635 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P05AtanSeries.lo) = N3.frac (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-30345706153252108951030960013574853656562825563142821420150583735622278746293285751176158627312324048722482273573085421279167566908552708828318142733527957 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P05AtanSeries.hi) = N3.frac (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P05AtanShifted.lo = N3.frac (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5643a49574fb2c06
  have hBridge21 : q11EdgeS003G013082P05AtanShifted.hi = N3.frac (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edab209c081de5e4
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P05AtanSeries.lo) = q11EdgeS003G013082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P05AtanSeries.hi) = q11EdgeS003G013082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6caadafb4382267a : q11EdgeS003G013082P05AtanPositive.lo = N3.frac (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ddffd56de70574f : q11EdgeS003G013082P05AtanPositive.hi = N3.frac (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P05AtanPositive_exact : atanP q11EdgeS003G013082P05AtanMagnitude = q11EdgeS003G013082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P05AtanMagnitude q11EdgeS003G013082P05AtanReduced q11EdgeS003G013082P05AtanShifted q11EdgeS003G013082P05AtanPositive
    q11EdgeS003G013082P05AtanReduced_exact q11EdgeS003G013082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P05AtanMagnitude = N3.frac (948568520236549520557) (165393621237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt7 : (1 : Int) * 165393621237500000000 < (948568520236549520557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783174898999049520556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P05AtanShifted.lo = N3.frac (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5643a49574fb2c06
  have hBridge24 : q11EdgeS003G013082P05AtanShifted.hi = N3.frac (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edab209c081de5e4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (34523738802927388778992148675143330888478762752354689258164837293448114072806264035460222584407099803630952054132670975998902137655136611374641267928990066687546901726311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P05AtanShifted.hi) = N3.frac (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (34523738802745450519203049247487234834413727225152032564513865553884576969608133060755052058630050925485581697971004311514135863737310655068162405768446107412170698587033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P05AtanShifted.lo) = N3.frac (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P05AtanPositive.lo = N3.frac (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6caadafb4382267a
  have hBridge46 : q11EdgeS003G013082P05AtanPositive.hi = N3.frac (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ddffd56de70574f
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P05AtanShifted.hi) = q11EdgeS003G013082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P05AtanShifted.lo) = q11EdgeS003G013082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P05AtanValue_exact : atanI q11EdgeS003G013082P05AtanArgument = q11EdgeS003G013082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P05AtanArgument q11EdgeS003G013082P05AtanMagnitude q11EdgeS003G013082P05AtanPositive q11EdgeS003G013082P05AtanValue
    q11EdgeS003G013082P05AtanMagnitude_exact q11EdgeS003G013082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P05AtanArgument = N3.frac (948568520236549520557) (165393621237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (165393621237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165393621237499999999 rfl
  have hInt7 : (0 : Int) * 165393621237500000000 ≤ (948568520236549520557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948568520236549520557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P05AtanPositive.lo = N3.frac (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6caadafb4382267a
  have hBridge10 : q11EdgeS003G013082P05AtanPositive.hi = N3.frac (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ddffd56de70574f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1537304687238 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75537431672886408109388417669227331791290306068124432818051415881013361166747557980900558327638283636057767606755693618081472272081457868439175545303172440225656428560384 rfl
  have hInt13 : (279622487575931347792906839875548379953120532141470269480547488100874492727658981903784107218380000775344156805430223642195396032100344283361466750444150994286369652800409 : Int) * 1099511627776 < ((1537304687238 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124454267454557318201842227260242074420187885343564278990589615580426453909001906706486731859021266004325384908606100271092506841836466841422998289960827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P05AtanPositive.lo) = N3.frac (1537304687238) 1099511627776 := root129_rdn_cert (1537304687238 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1537304687240 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75588965820354153207940349425716871842551441402190580452041198901739497153082216027262640720058718305704162297319491151662177462989417225687640287533771359772639003410431 rfl
  have hInt17 : (279622487576113286053695897798841694638741720893320273205255850797496473389900318035796476819535796976926463612525188054882078068594979209113815508174284577111056725116007 : Int) * 1099511627776 ≤ (1537304687240 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124402733307089573103290295503752534368926750009498131356599832559700317922667248660124649466600831334678990218042302737511801650928507484174533547730228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G013082P05AtanPositive.hi) = N3.frac (1537304687240) 1099511627776 := root129_rup_cert (1537304687240 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P05AtanValue.lo = N3.frac (768652343619) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G013082P05AtanValue.hi = N3.frac (192163085905) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537304687238 : Int) * 549755813888 = (768652343619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P05AtanPositive.lo) = q11EdgeS003G013082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537304687240 : Int) * 137438953472 = (192163085905 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P05AtanPositive.hi) = q11EdgeS003G013082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P05 : EV := ⟨⟨((-555451491869 : Rat) / 1099511627776), ((-277725745933 : Rat) / 549755813888)⟩, ⟨((921195784367 : Rat) / 2199023255552), ((921195784369 : Rat) / 2199023255552)⟩, ⟨((768652343619 : Rat) / 549755813888), ((192163085905 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G013082P05AtU_exact : edge q11EdgeS003G013082P05U q11EdgeS003G013082Y = q11EdgeS003G013082P05 := by
  refine q11Edge082_exact q11EdgeS003G013082P05U q11EdgeS003G013082Y q11EdgeS003G013082P05LogArgument q11EdgeS003G013082P05AtanArgument q11EdgeS003G013082P05LogValue q11EdgeS003G013082P05AtanValue q11EdgeS003G013082P05
    q11EdgeS003G013082P05LogArgument_exact q11EdgeS003G013082P05AtanArgument_exact q11EdgeS003G013082P05LogValue_exact q11EdgeS003G013082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P05U = N3.frac (948568520236549520557) (633346156616709402500) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (633346156616709402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633346156616709402499 rfl
  have hInt18 : (0 : Int) * 633346156616709402500 ≤ (948568520236549520557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948568520236549520557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P05LogValue.lo = N3.frac (921195784367) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082P05LogValue.hi = N3.frac (921195784369) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (921195784367 : Int) * (2199023255552 : Int) = (921195784367 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) = N3.frac (921195784367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (921195784369 : Int) * (2199023255552 : Int) = (921195784369 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) = N3.frac (921195784369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P05AtanValue.lo = N3.frac (768652343619) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G013082P05AtanValue.hi = N3.frac (192163085905) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((921195784367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1277827471185 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1277827471185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (948568520236549520557 : Int) * (-1277827471185 : Int) * (278548585442924635225415745536000 : Int) = (-242421382691913514372675096530009 : Int) * 633346156616709402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) - (1 : Rat))) = N3.frac (-242421382691913514372675096530009) (278548585442924635225415745536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (768652343619 : Int) * (2176160823772848712698560512 : Int) = (794563716148984912553203125 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.lo) = N3.frac (794563716148984912553203125) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-242421382691913514372675096530009 : Int) * 2176160823772848712698560512 + (794563716148984912553203125 : Int) * 278548585442924635225415745536000) * (278548585442924635225415745536000 : Int) = (-140717227024843445565865096530009 : Int) * 278548585442924635225415745536000 * 2176160823772848712698560512 := rfl
  have hBridge57 : ((q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.lo)) = N3.frac (-140717227024843445565865096530009) (278548585442924635225415745536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((921195784369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1277827471183 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1277827471183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (633346156616709402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (948568520236549520557 : Int) * (-1277827471183 : Int) * (1392742927214623176127078727680000 : Int) = (-1212106913457670434822902383608931 : Int) * 633346156616709402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1212106913457670434822902383608931) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (544040205943212178174640128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (192163085905 : Int) * (544040205943212178174640128 : Int) = (198640929037504655671484375 : Int) * 253338462646683761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.hi) = N3.frac (198640929037504655671484375) (544040205943212178174640128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (544040205943212178174640128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1212106913457670434822902383608931 : Int) * 544040205943212178174640128 + (198640929037504655671484375 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (-703586135121658516303902383608931 : Int) * 1392742927214623176127078727680000 * 544040205943212178174640128 := rfl
  have hBridge77 : ((q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.hi)) = N3.frac (-703586135121658516303902383608931) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (278548585442924635225415745536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-555451491869 : Int) * 278548585442924635225415745536000 ≤ (-140717227024843445565865096530009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61550360801023256400512224854016 rfl
  have hInt80 : (-140717227024843445565865096530009 : Int) * 1099511627776 < ((-555451491869 : Int)+1) * 278548585442924635225415745536000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216998224641901378824903520681983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.lo))) = N3.frac (-555451491869) 1099511627776 := root129_rdn_cert (-555451491869 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-555451491866 : Int)-1) * 1392742927214623176127078727680000 < (-703586135121658516303902383608931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335599023903033563554122557292543 rfl
  have hInt84 : (-703586135121658516303902383608931 : Int) * 1099511627776 ≤ (-555451491866 : Int) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057143903311589612572956170387456 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.hi))) = N3.frac (-555451491866) 1099511627776 := root129_rup_cert (-555451491866 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P05.g.lo = N3.frac (-555451491869) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-555451491869 : Int) * 1099511627776 = (-555451491869 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.lo))) = q11EdgeS003G013082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P05.g.hi = N3.frac (-277725745933) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-555451491866 : Int) * 549755813888 = (-277725745933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P05AtanValue.hi))) = q11EdgeS003G013082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P05.l.lo = N3.frac (921195784367) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (921195784367 : Int) * 2199023255552 = (921195784367 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.lo) = q11EdgeS003G013082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P05.l.hi = N3.frac (921195784369) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (921195784369 : Int) * 2199023255552 = (921195784369 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P05LogValue.hi) = q11EdgeS003G013082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P05.a.lo = N3.frac (768652343619) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (768652343619 : Int) * 549755813888 = (768652343619 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G013082P05AtanValue.lo = q11EdgeS003G013082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P05.a.hi = N3.frac (192163085905) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192163085905 : Int) * 137438953472 = (192163085905 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G013082P05AtanValue.hi = q11EdgeS003G013082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P05_exact : edge (q11EdgeS003G013082X - pinnedEdge 5) q11EdgeS003G013082Y = q11EdgeS003G013082P05 := by
  rw [q11EdgeS003G013082P05U_exact]
  exact q11EdgeS003G013082P05AtU_exact

end Li2Lean.P0.Q11Data
end
