/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States16_23
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.FourierState081
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import Q11FourierCross081
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11LiteralEndpointPi082FS24 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352062659827 : Rat) / 1099511627776), ((-352062659801 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS24_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 24 = q11LiteralEndpointPi082FS24 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 23 q11LiteralEndpointPi082FS23 q11LiteralEndpointPi082FS24
    q11LiteralEndpointPi082FS23_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS24.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS24.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS24.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS24.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS24.v.lo = N3.frac (-352062659827) 1099511627776 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS24.v.hi = N3.frac (-352062659801) 1099511627776 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS24.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS24.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS23.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS23.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS23.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS23.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS23.v.lo = N3.frac (-2750938409) 8589934592 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS23.v.hi = N3.frac (-352120116327) 1099511627776 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS23.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS23.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((57456525 : Rat) / 1099511627776) = N3.frac (57456525) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 23 (pt 0)).lo = ((57456525 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 23 (pt 0)).lo = N3.frac (57456525) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((28728263 : Rat) / 549755813888) = N3.frac (28728263) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 23 (pt 0)).hi = ((28728263 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 23 (pt 0)).hi = N3.frac (28728263) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS23.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS23.c1) - q11LiteralEndpointPi082FS23.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS23.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS23.s1) - q11LiteralEndpointPi082FS23.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (23 : Nat) + 1 = 24 := by decide +kernel
  have hBridge41 : (24 : Rat) = N3.frac (24) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (24 : Int)
  have hBridge42 : (((23 : Nat) : Rat) + 1) = (24 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((23 : Nat) : Rat) + 1) = N3.frac (24) 1 := hBridge42.trans hBridge41
  have hInteger44 : (24 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS23.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (57456525 : Int) * 1099511627776 = (57456525 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo) = N3.frac (57456525) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 73 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-2750938409 : Int) * 1099511627776 + (57456525 : Int) * 8589934592) * ((1 * 2 ^ 73 : Nat) : Int) = (-3024195220199476035584 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS23.v.lo + (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo)) = N3.frac (-3024195220199476035584) ((1 * 2 ^ 73 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 73) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352062659827 : Int) * ((1 * 2 ^ 73 : Nat) : Int) ≤ (-3024195220199476035584 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-3024195220199476035584 : Int) * 1099511627776 < ((-352062659827 : Int) + 1) * ((1 * 2 ^ 73 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9444732965739290427391 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS23.v.lo + (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo))) = N3.frac (-352062659827) 1099511627776 := FourierCross.rdnCert (-352062659827 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (28728263 : Int) * 549755813888 = (28728263 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi) = N3.frac (28728263) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-352120116327 : Int) * 549755813888 + (28728263 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193548494078472815116288 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS23.v.hi + (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi)) = N3.frac (-193548494078472815116288) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352062659801 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193548494078472815116288 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger68 : (-193548494078472815116288 : Int) * 1099511627776 ≤ (-352062659801 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS23.v.hi + (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi))) = N3.frac (-352062659801) 1099511627776 := FourierCross.rupCert (-352062659801 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (57456525 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS23.d.lo + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS23.d.lo + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (28728263 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger80)
  have hInteger82 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS23.d.hi + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger82)
  have hInteger84 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS23.d.hi + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS23.c1 = q11LiteralEndpointPi082FS24.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS23.c1) - q11LiteralEndpointPi082FS23.c0) = q11LiteralEndpointPi082FS24.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS23.s1 = q11LiteralEndpointPi082FS24.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS23.s1) - q11LiteralEndpointPi082FS23.s0) = q11LiteralEndpointPi082FS24.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352062659827 : Int) * 1099511627776 = (-352062659827 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS23.v.lo + (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo))) = q11LiteralEndpointPi082FS24.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger95
  have hInteger97 : (-352062659801 : Int) * 1099511627776 = (-352062659801 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS23.v.hi + (q11LiteralEndpointPi082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi))) = q11LiteralEndpointPi082FS24.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS23.d.lo + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo))) = q11LiteralEndpointPi082FS24.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS23.d.hi + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi))) = q11LiteralEndpointPi082FS24.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS25 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176198090969 : Rat) / 549755813888), ((-352396181911 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS25_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 25 = q11LiteralEndpointPi082FS25 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 24 q11LiteralEndpointPi082FS24 q11LiteralEndpointPi082FS25
    q11LiteralEndpointPi082FS24_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS25.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS25.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS25.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS25.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS25.v.lo = N3.frac (-176198090969) 549755813888 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS25.v.hi = N3.frac (-352396181911) 1099511627776 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS25.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS25.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS24.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS24.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS24.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS24.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS24.v.lo = N3.frac (-352062659827) 1099511627776 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS24.v.hi = N3.frac (-352062659801) 1099511627776 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS24.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS24.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((166761055 : Rat) / 549755813888) = N3.frac (166761055) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 24 (pt 0)).lo = ((166761055 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 24 (pt 0)).lo = N3.frac (166761055) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((333522111 : Rat) / 1099511627776) = N3.frac (333522111) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 24 (pt 0)).hi = ((333522111 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 24 (pt 0)).hi = N3.frac (333522111) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS24.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS24.c1) - q11LiteralEndpointPi082FS24.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS24.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS24.s1) - q11LiteralEndpointPi082FS24.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (24 : Nat) + 1 = 25 := by decide +kernel
  have hBridge41 : (25 : Rat) = N3.frac (25) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (25 : Int)
  have hBridge42 : (((24 : Nat) : Rat) + 1) = (25 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((24 : Nat) : Rat) + 1) = N3.frac (25) 1 := hBridge42.trans hBridge41
  have hInteger44 : (25 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS24.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (333522111 : Int) * 1099511627776 = (-333522111 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi) = N3.frac (-333522111) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352062659827 : Int) * 1099511627776 + (-333522111 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387463699624697830309888 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS24.v.lo + (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi)) = N3.frac (-387463699624697830309888) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352396181938 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387463699624697830309888 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387463699624697830309888 : Int) * 1099511627776 < ((-352396181938 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS24.v.lo + (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi))) = N3.frac (-352396181938) 1099511627776 := FourierCross.rdnCert (-352396181938 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (166761055 : Int) * 549755813888 = (-166761055 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo) = N3.frac (-166761055) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352062659801 : Int) * 549755813888 + (-166761055 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193731849797505508179968 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS24.v.hi + (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo)) = N3.frac (-193731849797505508179968) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352396181911 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193731849797505508179968 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (-193731849797505508179968 : Int) * 1099511627776 ≤ (-352396181911 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS24.v.hi + (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo))) = N3.frac (-352396181911) 1099511627776 := FourierCross.rupCert (-352396181911 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (166761055 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS24.d.lo + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS24.d.lo + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (333522111 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS24.d.hi + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS24.d.hi + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS24.c1 = q11LiteralEndpointPi082FS25.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS24.c1) - q11LiteralEndpointPi082FS24.c0) = q11LiteralEndpointPi082FS25.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS24.s1 = q11LiteralEndpointPi082FS25.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS24.s1) - q11LiteralEndpointPi082FS24.s0) = q11LiteralEndpointPi082FS25.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352396181938 : Int) * 549755813888 = (-176198090969 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS24.v.lo + (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi))) = q11LiteralEndpointPi082FS25.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger59 hInteger94
  have hInteger96 : (-352396181911 : Int) * 1099511627776 = (-352396181911 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS24.v.hi + (q11LiteralEndpointPi082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo))) = q11LiteralEndpointPi082FS25.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS24.d.lo + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo))) = q11LiteralEndpointPi082FS25.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS24.d.hi + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi))) = q11LiteralEndpointPi082FS25.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpointPi082FS26 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-88001523809 : Rat) / 274877906944), ((-44000761901 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS26_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 26 = q11LiteralEndpointPi082FS26 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 25 q11LiteralEndpointPi082FS25 q11LiteralEndpointPi082FS26
    q11LiteralEndpointPi082FS25_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS26.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS26.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS26.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS26.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS26.v.lo = N3.frac (-88001523809) 274877906944 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS26.v.hi = N3.frac (-44000761901) 137438953472 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS26.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS26.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS25.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS25.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS25.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS25.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS25.v.lo = N3.frac (-176198090969) 549755813888 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS25.v.hi = N3.frac (-352396181911) 1099511627776 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS25.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS25.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((195043351 : Rat) / 549755813888) = N3.frac (195043351) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 25 (pt 0)).lo = ((195043351 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 25 (pt 0)).lo = N3.frac (195043351) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((390086703 : Rat) / 1099511627776) = N3.frac (390086703) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 25 (pt 0)).hi = ((390086703 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 25 (pt 0)).hi = N3.frac (390086703) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS25.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS25.c1) - q11LiteralEndpointPi082FS25.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS25.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS25.s1) - q11LiteralEndpointPi082FS25.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (25 : Nat) + 1 = 26 := by decide +kernel
  have hBridge41 : (26 : Rat) = N3.frac (26) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (26 : Int)
  have hBridge42 : (((25 : Nat) : Rat) + 1) = (26 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((25 : Nat) : Rat) + 1) = N3.frac (26) 1 := hBridge42.trans hBridge41
  have hInteger44 : (26 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS25.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (195043351 : Int) * 549755813888 = (195043351 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo) = N3.frac (195043351) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-176198090969 : Int) * 549755813888 + (195043351 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (-96758698690002009718784 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS25.v.lo + (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo)) = N3.frac (-96758698690002009718784) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352006095236 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (-96758698690002009718784 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-96758698690002009718784 : Int) * 1099511627776 < ((-352006095236 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS25.v.lo + (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo))) = N3.frac (-352006095236) 1099511627776 := FourierCross.rdnCert (-352006095236 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (390086703 : Int) * 1099511627776 = (390086703 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi) = N3.frac (390086703) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352396181911 : Int) * 1099511627776 + (390086703 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387034794729221713297408 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS25.v.hi + (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi)) = N3.frac (-387034794729221713297408) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352006095208 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387034794729221713297408 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387034794729221713297408 : Int) * 1099511627776 ≤ (-352006095208 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS25.v.hi + (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi))) = N3.frac (-352006095208) 1099511627776 := FourierCross.rupCert (-352006095208 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (195043351 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS25.d.lo + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS25.d.lo + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (390086703 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS25.d.hi + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS25.d.hi + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS25.c1 = q11LiteralEndpointPi082FS26.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS25.c1) - q11LiteralEndpointPi082FS25.c0) = q11LiteralEndpointPi082FS26.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS25.s1 = q11LiteralEndpointPi082FS26.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS25.s1) - q11LiteralEndpointPi082FS25.s0) = q11LiteralEndpointPi082FS26.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-352006095236 : Int) * 274877906944 = (-88001523809 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS25.v.lo + (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo))) = q11LiteralEndpointPi082FS26.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger94 hInteger95
  have hInteger97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger98 : (-352006095208 : Int) * 137438953472 = (-44000761901 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS25.v.hi + (q11LiteralEndpointPi082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi))) = q11LiteralEndpointPi082FS26.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger97 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS25.d.lo + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo))) = q11LiteralEndpointPi082FS26.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS25.d.hi + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi))) = q11LiteralEndpointPi082FS26.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge99, hBridge101, hBridge102⟩
def q11LiteralEndpointPi082FS27 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176117811517 : Rat) / 549755813888), ((-352235623005 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS27_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 27 = q11LiteralEndpointPi082FS27 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 26 q11LiteralEndpointPi082FS26 q11LiteralEndpointPi082FS27
    q11LiteralEndpointPi082FS26_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS27.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS27.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS27.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS27.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS27.v.lo = N3.frac (-176117811517) 549755813888 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS27.v.hi = N3.frac (-352235623005) 1099511627776 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS27.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS27.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS26.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS26.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS26.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS26.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS26.v.lo = N3.frac (-88001523809) 274877906944 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS26.v.hi = N3.frac (-44000761901) 137438953472 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS26.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS26.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((229527797 : Rat) / 1099511627776) = N3.frac (229527797) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 26 (pt 0)).lo = ((229527797 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 26 (pt 0)).lo = N3.frac (229527797) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((114763899 : Rat) / 549755813888) = N3.frac (114763899) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 26 (pt 0)).hi = ((114763899 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 26 (pt 0)).hi = N3.frac (114763899) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS26.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS26.c1) - q11LiteralEndpointPi082FS26.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS26.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS26.s1) - q11LiteralEndpointPi082FS26.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (26 : Nat) + 1 = 27 := by decide +kernel
  have hBridge41 : (27 : Rat) = N3.frac (27) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (27 : Int)
  have hBridge42 : (((26 : Nat) : Rat) + 1) = (27 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((26 : Nat) : Rat) + 1) = N3.frac (27) 1 := hBridge42.trans hBridge41
  have hInteger44 : (27 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS26.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (114763899 : Int) * 549755813888 = (-114763899 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi) = N3.frac (-114763899) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-88001523809 : Int) * 549755813888 + (-114763899 : Int) * 274877906944) * ((1 * 2 ^ 77 : Nat) : Int) = (-48410895405350857474048 : Int) * 274877906944 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS26.v.lo + (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi)) = N3.frac (-48410895405350857474048) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352235623034 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48410895405350857474048 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48410895405350857474048 : Int) * 1099511627776 < ((-352235623034 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS26.v.lo + (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi))) = N3.frac (-352235623034) 1099511627776 := FourierCross.rdnCert (-352235623034 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (-1 : Int) * (229527797 : Int) * 1099511627776 = (-229527797 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo) = N3.frac (-229527797) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger64 : ((-44000761901 : Int) * 1099511627776 + (-229527797 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (-48410895401365127823360 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS26.v.hi + (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo)) = N3.frac (-48410895401365127823360) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger63 hInteger60 hInteger53 hInteger64)
  have hInteger66 : ((-352235623005 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (-48410895401365127823360 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger67 : (-48410895401365127823360 : Int) * 1099511627776 ≤ (-352235623005 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS26.v.hi + (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo))) = N3.frac (-352235623005) 1099511627776 := FourierCross.rupCert (-352235623005 : Int) hInteger56 hBridge65 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (229527797 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS26.d.lo + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS26.d.lo + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (114763899 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS26.d.hi + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS26.d.hi + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS26.c1 = q11LiteralEndpointPi082FS27.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS26.c1) - q11LiteralEndpointPi082FS26.c0) = q11LiteralEndpointPi082FS27.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS26.s1 = q11LiteralEndpointPi082FS27.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS26.s1) - q11LiteralEndpointPi082FS26.s0) = q11LiteralEndpointPi082FS27.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352235623034 : Int) * 549755813888 = (-176117811517 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS26.v.lo + (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi))) = q11LiteralEndpointPi082FS27.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger60 hInteger49 hInteger94
  have hInteger96 : (-352235623005 : Int) * 1099511627776 = (-352235623005 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS26.v.hi + (q11LiteralEndpointPi082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo))) = q11LiteralEndpointPi082FS27.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger60 hInteger60 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS26.d.lo + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo))) = q11LiteralEndpointPi082FS27.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger60 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS26.d.hi + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi))) = q11LiteralEndpointPi082FS27.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger60 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpointPi082FS28 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-1376039711 : Rat) / 4294967296), ((-176133082993 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS28_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 28 = q11LiteralEndpointPi082FS28 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 27 q11LiteralEndpointPi082FS27 q11LiteralEndpointPi082FS28
    q11LiteralEndpointPi082FS27_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS28.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS28.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS28.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS28.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS28.v.lo = N3.frac (-1376039711) 4294967296 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS28.v.hi = N3.frac (-176133082993) 549755813888 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS28.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS28.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS27.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS27.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS27.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS27.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS27.v.lo = N3.frac (-176117811517) 549755813888 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS27.v.hi = N3.frac (-352235623005) 1099511627776 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS27.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS27.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-15271491 : Rat) / 549755813888) = N3.frac (-15271491) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 27 (pt 0)).lo = ((-15271491 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 27 (pt 0)).lo = N3.frac (-15271491) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-30542981 : Rat) / 1099511627776) = N3.frac (-30542981) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 27 (pt 0)).hi = ((-30542981 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 27 (pt 0)).hi = N3.frac (-30542981) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS27.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS27.c1) - q11LiteralEndpointPi082FS27.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS27.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS27.s1) - q11LiteralEndpointPi082FS27.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (27 : Nat) + 1 = 28 := by decide +kernel
  have hBridge41 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (28 : Int)
  have hBridge42 : (((27 : Nat) : Rat) + 1) = (28 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((27 : Nat) : Rat) + 1) = N3.frac (28) 1 := hBridge42.trans hBridge41
  have hInteger44 : (28 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS27.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-15271491 : Int) * 549755813888 = (-15271491 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo) = N3.frac (-15271491) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-176117811517 : Int) * 549755813888 + (-15271491 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (-96830186401665703215104 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS27.v.lo + (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo)) = N3.frac (-96830186401665703215104) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352266166016 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (-96830186401665703215104 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-96830186401665703215104 : Int) * 1099511627776 < ((-352266166016 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS27.v.lo + (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo))) = N3.frac (-352266166016) 1099511627776 := FourierCross.rdnCert (-352266166016 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-30542981 : Int) * 1099511627776 = (-30542981 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi) = N3.frac (-30542981) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352235623005 : Int) * 1099511627776 + (-30542981 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387320745573677464027136 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS27.v.hi + (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi)) = N3.frac (-387320745573677464027136) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352266165986 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387320745573677464027136 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387320745573677464027136 : Int) * 1099511627776 ≤ (-352266165986 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS27.v.hi + (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi))) = N3.frac (-352266165986) 1099511627776 := FourierCross.rupCert (-352266165986 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-15271491 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS27.d.lo + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS27.d.lo + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-30542981 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS27.d.hi + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS27.d.hi + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS27.c1 = q11LiteralEndpointPi082FS28.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS27.c1) - q11LiteralEndpointPi082FS27.c0) = q11LiteralEndpointPi082FS28.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS27.s1 = q11LiteralEndpointPi082FS28.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS27.s1) - q11LiteralEndpointPi082FS27.s0) = q11LiteralEndpointPi082FS28.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-352266166016 : Int) * 4294967296 = (-1376039711 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS27.v.lo + (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo))) = q11LiteralEndpointPi082FS28.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger94 hInteger95
  have hInteger97 : (-352266165986 : Int) * 549755813888 = (-176133082993 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS27.v.hi + (q11LiteralEndpointPi082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi))) = q11LiteralEndpointPi082FS28.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS27.d.lo + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo))) = q11LiteralEndpointPi082FS28.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS27.d.hi + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi))) = q11LiteralEndpointPi082FS28.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS29 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176014299273 : Rat) / 549755813888), ((-352028598515 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS29_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 29 = q11LiteralEndpointPi082FS29 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 28 q11LiteralEndpointPi082FS28 q11LiteralEndpointPi082FS29
    q11LiteralEndpointPi082FS28_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS29.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS29.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS29.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS29.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS29.v.lo = N3.frac (-176014299273) 549755813888 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS29.v.hi = N3.frac (-352028598515) 1099511627776 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS29.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS29.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS28.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS28.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS28.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS28.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS28.v.lo = N3.frac (-1376039711) 4294967296 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS28.v.hi = N3.frac (-176133082993) 549755813888 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS28.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS28.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-237567471 : Rat) / 1099511627776) = N3.frac (-237567471) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 28 (pt 0)).lo = ((-237567471 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 28 (pt 0)).lo = N3.frac (-237567471) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-118783735 : Rat) / 549755813888) = N3.frac (-118783735) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 28 (pt 0)).hi = ((-118783735 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 28 (pt 0)).hi = N3.frac (-118783735) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS28.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS28.c1) - q11LiteralEndpointPi082FS28.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS28.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS28.s1) - q11LiteralEndpointPi082FS28.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (28 : Nat) + 1 = 29 := by decide +kernel
  have hBridge41 : (29 : Rat) = N3.frac (29) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (29 : Int)
  have hBridge42 : (((28 : Nat) : Rat) + 1) = (29 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((28 : Nat) : Rat) + 1) = N3.frac (29) 1 := hBridge42.trans hBridge41
  have hInteger44 : (29 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS28.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-118783735 : Int) * 549755813888 = (118783735 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi) = N3.frac (118783735) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 71 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 71 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-1376039711 : Int) * 549755813888 + (118783735 : Int) * 4294967296) * ((1 * 2 ^ 71 : Nat) : Int) = (-755975659005891575808 : Int) * 4294967296 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS28.v.lo + (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi)) = N3.frac (-755975659005891575808) ((1 * 2 ^ 71 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 71) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 71 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352028598546 : Int) * ((1 * 2 ^ 71 : Nat) : Int) ≤ (-755975659005891575808 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-755975659005891575808 : Int) * 1099511627776 < ((-352028598546 : Int) + 1) * ((1 * 2 ^ 71 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2361183241434822606847 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS28.v.lo + (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi))) = N3.frac (-352028598546) 1099511627776 := FourierCross.rdnCert (-352028598546 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (-1 : Int) * (-237567471 : Int) * 1099511627776 = (237567471 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo) = N3.frac (237567471) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-176133082993 : Int) * 1099511627776 + (237567471 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193529768688465813176320 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS28.v.hi + (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo)) = N3.frac (-193529768688465813176320) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352028598515 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193529768688465813176320 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger68 : (-193529768688465813176320 : Int) * 1099511627776 ≤ (-352028598515 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS28.v.hi + (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo))) = N3.frac (-352028598515) 1099511627776 := FourierCross.rupCert (-352028598515 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-237567471 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS28.d.lo + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS28.d.lo + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-118783735 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS28.d.hi + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS28.d.hi + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS28.c1 = q11LiteralEndpointPi082FS29.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS28.c1) - q11LiteralEndpointPi082FS28.c0) = q11LiteralEndpointPi082FS29.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS28.s1 = q11LiteralEndpointPi082FS29.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS28.s1) - q11LiteralEndpointPi082FS28.s0) = q11LiteralEndpointPi082FS29.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352028598546 : Int) * 549755813888 = (-176014299273 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS28.v.lo + (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi))) = q11LiteralEndpointPi082FS29.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger60 hInteger49 hInteger95
  have hInteger97 : (-352028598515 : Int) * 1099511627776 = (-352028598515 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS28.v.hi + (q11LiteralEndpointPi082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo))) = q11LiteralEndpointPi082FS29.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger60 hInteger60 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS28.d.lo + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo))) = q11LiteralEndpointPi082FS29.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger60 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS28.d.hi + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi))) = q11LiteralEndpointPi082FS29.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger60 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS30 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352318852755 : Rat) / 1099511627776), ((-352318852723 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS30_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 30 = q11LiteralEndpointPi082FS30 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 29 q11LiteralEndpointPi082FS29 q11LiteralEndpointPi082FS30
    q11LiteralEndpointPi082FS29_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS30.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS30.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS30.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS30.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS30.v.lo = N3.frac (-352318852755) 1099511627776 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS30.v.hi = N3.frac (-352318852723) 1099511627776 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS30.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS30.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS29.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS29.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS29.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS29.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS29.v.lo = N3.frac (-176014299273) 549755813888 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS29.v.hi = N3.frac (-352028598515) 1099511627776 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS29.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS29.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-290254209 : Rat) / 1099511627776) = N3.frac (-290254209) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 29 (pt 0)).lo = ((-290254209 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 29 (pt 0)).lo = N3.frac (-290254209) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-2267611 : Rat) / 8589934592) = N3.frac (-2267611) 8589934592 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 29 (pt 0)).hi = ((-2267611 : Rat) / 8589934592) := by rfl
  have hBridge27 : (q11BTab.getD 29 (pt 0)).hi = N3.frac (-2267611) 8589934592 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS29.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS29.c1) - q11LiteralEndpointPi082FS29.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS29.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS29.s1) - q11LiteralEndpointPi082FS29.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (29 : Nat) + 1 = 30 := by decide +kernel
  have hBridge41 : (30 : Rat) = N3.frac (30) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (30 : Int)
  have hBridge42 : (((29 : Nat) : Rat) + 1) = (30 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((29 : Nat) : Rat) + 1) = N3.frac (30) 1 := hBridge42.trans hBridge41
  have hInteger44 : (30 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS29.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-290254209 : Int) * 1099511627776 = (-290254209 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo) = N3.frac (-290254209) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-176014299273 : Int) * 1099511627776 + (-290254209 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193689337644411456061440 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS29.v.lo + (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo)) = N3.frac (-193689337644411456061440) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352318852755 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193689337644411456061440 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193689337644411456061440 : Int) * 1099511627776 < ((-352318852755 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS29.v.lo + (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo))) = N3.frac (-352318852755) 1099511627776 := FourierCross.rdnCert (-352318852755 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (-2267611 : Int) * 8589934592 = (-2267611 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi) = N3.frac (-2267611) 8589934592 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 73 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-352028598515 : Int) * 8589934592 + (-2267611 : Int) * 1099511627776) * ((1 * 2 ^ 73 : Nat) : Int) = (-3026395900419051094016 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS29.v.hi + (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi)) = N3.frac (-3026395900419051094016) ((1 * 2 ^ 73 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 73) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352318852723 : Int) - 1) * ((1 * 2 ^ 73 : Nat) : Int) < (-3026395900419051094016 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9444732965739290427391 rfl
  have hInteger68 : (-3026395900419051094016 : Int) * 1099511627776 ≤ (-352318852723 : Int) * ((1 * 2 ^ 73 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS29.v.hi + (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi))) = N3.frac (-352318852723) 1099511627776 := FourierCross.rupCert (-352318852723 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-290254209 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS29.d.lo + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS29.d.lo + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-2267611 : Int) * 8589934592 = (0 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge81 : (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi) = N3.frac (0) 8589934592 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger80)
  have hInteger82 : ((0 : Int) * 8589934592 + (0 : Int) * 1) * 8589934592 = (0 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS29.d.hi + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi)) = N3.frac (0) 8589934592 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger82)
  have hInteger84 : 0 < (8589934592 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 8589934592 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 8589934592 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS29.d.hi + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS29.c1 = q11LiteralEndpointPi082FS30.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS29.c1) - q11LiteralEndpointPi082FS29.c0) = q11LiteralEndpointPi082FS30.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS29.s1 = q11LiteralEndpointPi082FS30.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS29.s1) - q11LiteralEndpointPi082FS29.s0) = q11LiteralEndpointPi082FS30.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352318852755 : Int) * 1099511627776 = (-352318852755 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS29.v.lo + (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo))) = q11LiteralEndpointPi082FS30.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger95
  have hInteger97 : (-352318852723 : Int) * 1099511627776 = (-352318852723 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS29.v.hi + (q11LiteralEndpointPi082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi))) = q11LiteralEndpointPi082FS30.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS29.d.lo + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo))) = q11LiteralEndpointPi082FS30.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS29.d.hi + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi))) = q11LiteralEndpointPi082FS30.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS31 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176067245853 : Rat) / 549755813888), ((-352134491673 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS31_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 31 = q11LiteralEndpointPi082FS31 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 30 q11LiteralEndpointPi082FS30 q11LiteralEndpointPi082FS31
    q11LiteralEndpointPi082FS30_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS31.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS31.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS31.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS31.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS31.v.lo = N3.frac (-176067245853) 549755813888 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS31.v.hi = N3.frac (-352134491673) 1099511627776 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS31.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS31.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS30.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS30.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS30.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS30.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS30.v.lo = N3.frac (-352318852755) 1099511627776 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS30.v.hi = N3.frac (-352318852723) 1099511627776 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS30.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS30.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-92180525 : Rat) / 549755813888) = N3.frac (-92180525) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 30 (pt 0)).lo = ((-92180525 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 30 (pt 0)).lo = N3.frac (-92180525) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-184361049 : Rat) / 1099511627776) = N3.frac (-184361049) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 30 (pt 0)).hi = ((-184361049 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 30 (pt 0)).hi = N3.frac (-184361049) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS30.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS30.c1) - q11LiteralEndpointPi082FS30.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS30.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS30.s1) - q11LiteralEndpointPi082FS30.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (30 : Nat) + 1 = 31 := by decide +kernel
  have hBridge41 : (31 : Rat) = N3.frac (31) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (31 : Int)
  have hBridge42 : (((30 : Nat) : Rat) + 1) = (31 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((30 : Nat) : Rat) + 1) = N3.frac (31) 1 := hBridge42.trans hBridge41
  have hInteger44 : (31 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS30.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-184361049 : Int) * 1099511627776 = (184361049 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi) = N3.frac (184361049) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352318852755 : Int) * 1099511627776 + (184361049 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387175968171738431225856 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS30.v.lo + (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi)) = N3.frac (-387175968171738431225856) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352134491706 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387175968171738431225856 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387175968171738431225856 : Int) * 1099511627776 < ((-352134491706 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS30.v.lo + (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi))) = N3.frac (-352134491706) 1099511627776 := FourierCross.rdnCert (-352134491706 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (-92180525 : Int) * 549755813888 = (92180525 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo) = N3.frac (92180525) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352318852723 : Int) * 549755813888 + (92180525 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193587984067727273754624 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS30.v.hi + (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo)) = N3.frac (-193587984067727273754624) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352134491673 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193587984067727273754624 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (-193587984067727273754624 : Int) * 1099511627776 ≤ (-352134491673 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS30.v.hi + (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo))) = N3.frac (-352134491673) 1099511627776 := FourierCross.rupCert (-352134491673 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-92180525 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS30.d.lo + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS30.d.lo + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-184361049 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS30.d.hi + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS30.d.hi + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS30.c1 = q11LiteralEndpointPi082FS31.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS30.c1) - q11LiteralEndpointPi082FS30.c0) = q11LiteralEndpointPi082FS31.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS30.s1 = q11LiteralEndpointPi082FS31.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS30.s1) - q11LiteralEndpointPi082FS30.s0) = q11LiteralEndpointPi082FS31.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352134491706 : Int) * 549755813888 = (-176067245853 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS30.v.lo + (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi))) = q11LiteralEndpointPi082FS31.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger59 hInteger94
  have hInteger96 : (-352134491673 : Int) * 1099511627776 = (-352134491673 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS30.v.hi + (q11LiteralEndpointPi082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo))) = q11LiteralEndpointPi082FS31.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS30.d.lo + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo))) = q11LiteralEndpointPi082FS31.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS30.d.hi + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi))) = q11LiteralEndpointPi082FS31.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩

end Li2Lean.P0.Q11Data
end
