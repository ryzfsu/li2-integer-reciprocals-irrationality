/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States16_23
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
def q11LiteralEndpoint0082FS24 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((703844381419 : Rat) / 1099511627776), ((703844381445 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS24_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 24 = q11LiteralEndpoint0082FS24 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 23 q11LiteralEndpoint0082FS23 q11LiteralEndpoint0082FS24
    q11LiteralEndpoint0082FS23_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS24.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS24.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS24.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS24.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS24.v.lo = N3.frac (703844381419) 1099511627776 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS24.v.hi = N3.frac (703844381445) 1099511627776 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS24.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS24.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS23.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS23.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS23.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS23.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS23.v.lo = N3.frac (351893462447) 549755813888 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS23.v.hi = N3.frac (703786924919) 1099511627776 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS23.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS23.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((57456525 : Rat) / 1099511627776) = N3.frac (57456525) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 23 (pt 0)).lo = ((57456525 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 23 (pt 0)).lo = N3.frac (57456525) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((28728263 : Rat) / 549755813888) = N3.frac (28728263) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 23 (pt 0)).hi = ((28728263 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 23 (pt 0)).hi = N3.frac (28728263) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS23.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS23.c1) - q11LiteralEndpoint0082FS23.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS23.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS23.s1) - q11LiteralEndpoint0082FS23.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (23 : Nat) + 1 = 24 := by decide +kernel
  have hBridge40 : (24 : Rat) = N3.frac (24) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (24 : Int)
  have hBridge41 : (((23 : Nat) : Rat) + 1) = (24 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((23 : Nat) : Rat) + 1) = N3.frac (24) 1 := hBridge41.trans hBridge40
  have hInteger43 : (24 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS23.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (57456525 : Int) * 1099511627776 = (57456525 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo) = N3.frac (57456525) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((351893462447 : Int) * 1099511627776 + (57456525 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (386942540757498249347072 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS23.v.lo + (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo)) = N3.frac (386942540757498249347072) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (703844381419 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (386942540757498249347072 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (386942540757498249347072 : Int) * 1099511627776 < ((703844381419 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS23.v.lo + (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo))) = N3.frac (703844381419) 1099511627776 := FourierCross.rdnCert (703844381419 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (28728263 : Int) * 549755813888 = (28728263 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi) = N3.frac (28728263) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : ((703786924919 : Int) * 549755813888 + (28728263 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (386942540771791900508160 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge62 : (q11LiteralEndpoint0082FS23.v.hi + (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi)) = N3.frac (386942540771791900508160) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger51 hInteger52 hInteger61)
  have hInteger63 : ((703844381445 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (386942540771791900508160 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger64 : (386942540771791900508160 : Int) * 1099511627776 ≤ (703844381445 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge65 : (rup (q11LiteralEndpoint0082FS23.v.hi + (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi))) = N3.frac (703844381445) 1099511627776 := FourierCross.rupCert (703844381445 : Int) hInteger55 hBridge62 hInteger63 hInteger64
  have hInteger66 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge67 : (0 : Rat) ≤ ((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger66
  have hInteger68 : (0 : Int) * (57456525 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge69 : (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger70 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11LiteralEndpoint0082FS23.d.lo + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge69).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger73 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge75 : (rdn (q11LiteralEndpoint0082FS23.d.lo + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger72 hBridge71 hInteger73 hInteger74
  have hInteger76 : (0 : Int) * (28728263 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge77 : (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger76)
  have hInteger78 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (q11LiteralEndpoint0082FS23.d.hi + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge77).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger81 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger82 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpoint0082FS23.d.hi + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger80 hBridge79 hInteger81 hInteger82
  have hInteger84 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpoint0082FS23.c1 = q11LiteralEndpoint0082FS24.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hBridge86 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS23.c1) - q11LiteralEndpoint0082FS23.c0) = q11LiteralEndpoint0082FS24.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger87 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS23.s1 = q11LiteralEndpoint0082FS24.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS23.s1) - q11LiteralEndpoint0082FS23.s0) = q11LiteralEndpoint0082FS24.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (703844381419 : Int) * 1099511627776 = (703844381419 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpoint0082FS23.v.lo + (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).lo))) = q11LiteralEndpoint0082FS24.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger90
  have hInteger92 : (703844381445 : Int) * 1099511627776 = (703844381445 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS23.v.hi + (q11LiteralEndpoint0082FS23.c1 * (q11BTab.getD 23 (pt 0)).hi))) = q11LiteralEndpoint0082FS24.v.hi := by simpa only [hBridge65, hBridge6] using N3.eq hInteger48 hInteger48 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS23.d.lo + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).lo))) = q11LiteralEndpoint0082FS24.d.lo := by simpa only [hBridge75, hBridge7] using N3.eq hInteger48 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS23.d.hi + (((((23 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS23.s1) * (q11BTab.getD 23 (pt 0)).hi))) = q11LiteralEndpoint0082FS24.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger48 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge67]
  exact ⟨hBridge85, hBridge86, hBridge88, hBridge89, hBridge91, hBridge93, hBridge95, hBridge96⟩
def q11LiteralEndpoint0082FS25 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704177903529 : Rat) / 1099511627776), ((176044475889 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS25_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 25 = q11LiteralEndpoint0082FS25 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 24 q11LiteralEndpoint0082FS24 q11LiteralEndpoint0082FS25
    q11LiteralEndpoint0082FS24_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS25.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS25.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS25.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS25.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS25.v.lo = N3.frac (704177903529) 1099511627776 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS25.v.hi = N3.frac (176044475889) 274877906944 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS25.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS25.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS24.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS24.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS24.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS24.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS24.v.lo = N3.frac (703844381419) 1099511627776 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS24.v.hi = N3.frac (703844381445) 1099511627776 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS24.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS24.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS24, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((166761055 : Rat) / 549755813888) = N3.frac (166761055) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 24 (pt 0)).lo = ((166761055 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 24 (pt 0)).lo = N3.frac (166761055) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((333522111 : Rat) / 1099511627776) = N3.frac (333522111) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 24 (pt 0)).hi = ((333522111 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 24 (pt 0)).hi = N3.frac (333522111) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS24.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS24.c1) - q11LiteralEndpoint0082FS24.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS24.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS24.s1) - q11LiteralEndpoint0082FS24.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (24 : Nat) + 1 = 25 := by decide +kernel
  have hBridge40 : (25 : Rat) = N3.frac (25) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (25 : Int)
  have hBridge41 : (((24 : Nat) : Rat) + 1) = (25 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((24 : Nat) : Rat) + 1) = N3.frac (25) 1 := hBridge41.trans hBridge40
  have hInteger43 : (25 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS24.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (166761055 : Int) * 549755813888 = (166761055 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo) = N3.frac (166761055) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((703844381419 : Int) * 549755813888 + (166761055 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387125896476530942410752 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS24.v.lo + (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo)) = N3.frac (387125896476530942410752) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704177903529 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387125896476530942410752 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387125896476530942410752 : Int) * 1099511627776 < ((704177903529 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS24.v.lo + (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo))) = N3.frac (704177903529) 1099511627776 := FourierCross.rdnCert (704177903529 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (333522111 : Int) * 1099511627776 = (333522111 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi) = N3.frac (333522111) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((703844381445 : Int) * 1099511627776 + (333522111 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774251792982748698771456 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS24.v.hi + (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi)) = N3.frac (774251792982748698771456) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704177903556 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774251792982748698771456 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774251792982748698771456 : Int) * 1099511627776 ≤ (704177903556 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS24.v.hi + (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi))) = N3.frac (704177903556) 1099511627776 := FourierCross.rupCert (704177903556 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (166761055 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS24.d.lo + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS24.d.lo + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (333522111 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS24.d.hi + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS24.d.hi + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS24.c1 = q11LiteralEndpoint0082FS25.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS24.c1) - q11LiteralEndpoint0082FS24.c0) = q11LiteralEndpoint0082FS25.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS24.s1 = q11LiteralEndpoint0082FS25.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS24.s1) - q11LiteralEndpoint0082FS24.s0) = q11LiteralEndpoint0082FS25.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (704177903529 : Int) * 1099511627776 = (704177903529 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS24.v.lo + (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).lo))) = q11LiteralEndpoint0082FS25.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (704177903556 : Int) * 274877906944 = (176044475889 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS24.v.hi + (q11LiteralEndpoint0082FS24.c1 * (q11BTab.getD 24 (pt 0)).hi))) = q11LiteralEndpoint0082FS25.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger94 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS24.d.lo + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).lo))) = q11LiteralEndpoint0082FS25.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS24.d.hi + (((((24 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS24.s1) * (q11BTab.getD 24 (pt 0)).hi))) = q11LiteralEndpoint0082FS25.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS26 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704567990231 : Rat) / 1099511627776), ((704567990259 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS26_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 26 = q11LiteralEndpoint0082FS26 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 25 q11LiteralEndpoint0082FS25 q11LiteralEndpoint0082FS26
    q11LiteralEndpoint0082FS25_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS26.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS26.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS26.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS26.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS26.v.lo = N3.frac (704567990231) 1099511627776 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS26.v.hi = N3.frac (704567990259) 1099511627776 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS26.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS26.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS25.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS25.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS25.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS25.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS25.v.lo = N3.frac (704177903529) 1099511627776 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS25.v.hi = N3.frac (176044475889) 274877906944 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS25.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS25.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS25, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((195043351 : Rat) / 549755813888) = N3.frac (195043351) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 25 (pt 0)).lo = ((195043351 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 25 (pt 0)).lo = N3.frac (195043351) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((390086703 : Rat) / 1099511627776) = N3.frac (390086703) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 25 (pt 0)).hi = ((390086703 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 25 (pt 0)).hi = N3.frac (390086703) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS25.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS25.c1) - q11LiteralEndpoint0082FS25.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS25.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS25.s1) - q11LiteralEndpoint0082FS25.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (25 : Nat) + 1 = 26 := by decide +kernel
  have hBridge40 : (26 : Rat) = N3.frac (26) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (26 : Int)
  have hBridge41 : (((25 : Nat) : Rat) + 1) = (26 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((25 : Nat) : Rat) + 1) = N3.frac (26) 1 := hBridge41.trans hBridge40
  have hInteger43 : (26 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS25.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (195043351 : Int) * 549755813888 = (195043351 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo) = N3.frac (195043351) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((704177903529 : Int) * 549755813888 + (195043351 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387340348908875838128128 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS25.v.lo + (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo)) = N3.frac (387340348908875838128128) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704567990231 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387340348908875838128128 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387340348908875838128128 : Int) * 1099511627776 < ((704567990231 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS25.v.lo + (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo))) = N3.frac (704567990231) 1099511627776 := FourierCross.rdnCert (704567990231 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (390086703 : Int) * 1099511627776 = (390086703 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi) = N3.frac (390086703) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((176044475889 : Int) * 1099511627776 + (390086703 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (193670174462134500458496 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS25.v.hi + (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi)) = N3.frac (193670174462134500458496) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger51 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704567990259 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193670174462134500458496 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger67 : (193670174462134500458496 : Int) * 1099511627776 ≤ (704567990259 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS25.v.hi + (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi))) = N3.frac (704567990259) 1099511627776 := FourierCross.rupCert (704567990259 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (195043351 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS25.d.lo + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS25.d.lo + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (390086703 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS25.d.hi + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS25.d.hi + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS25.c1 = q11LiteralEndpoint0082FS26.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS25.c1) - q11LiteralEndpoint0082FS25.c0) = q11LiteralEndpoint0082FS26.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS25.s1 = q11LiteralEndpoint0082FS26.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS25.s1) - q11LiteralEndpoint0082FS25.s0) = q11LiteralEndpoint0082FS26.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704567990231 : Int) * 1099511627776 = (704567990231 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS25.v.lo + (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).lo))) = q11LiteralEndpoint0082FS26.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger93
  have hInteger95 : (704567990259 : Int) * 1099511627776 = (704567990259 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS25.v.hi + (q11LiteralEndpoint0082FS25.c1 * (q11BTab.getD 25 (pt 0)).hi))) = q11LiteralEndpoint0082FS26.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger51 hInteger51 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS25.d.lo + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).lo))) = q11LiteralEndpoint0082FS26.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS25.d.hi + (((((25 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS25.s1) * (q11BTab.getD 25 (pt 0)).hi))) = q11LiteralEndpoint0082FS26.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS27 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((176199379507 : Rat) / 274877906944), ((704797518057 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS27_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 27 = q11LiteralEndpoint0082FS27 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 26 q11LiteralEndpoint0082FS26 q11LiteralEndpoint0082FS27
    q11LiteralEndpoint0082FS26_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS27.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS27.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS27.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS27.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS27.v.lo = N3.frac (176199379507) 274877906944 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS27.v.hi = N3.frac (704797518057) 1099511627776 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS27.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS27.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS26.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS26.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS26.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS26.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS26.v.lo = N3.frac (704567990231) 1099511627776 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS26.v.hi = N3.frac (704567990259) 1099511627776 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS26.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS26.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS26, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((229527797 : Rat) / 1099511627776) = N3.frac (229527797) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 26 (pt 0)).lo = ((229527797 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 26 (pt 0)).lo = N3.frac (229527797) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((114763899 : Rat) / 549755813888) = N3.frac (114763899) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 26 (pt 0)).hi = ((114763899 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 26 (pt 0)).hi = N3.frac (114763899) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS26.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS26.c1) - q11LiteralEndpoint0082FS26.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS26.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS26.s1) - q11LiteralEndpoint0082FS26.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (26 : Nat) + 1 = 27 := by decide +kernel
  have hBridge40 : (27 : Rat) = N3.frac (27) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (27 : Int)
  have hBridge41 : (((26 : Nat) : Rat) + 1) = (27 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((26 : Nat) : Rat) + 1) = N3.frac (27) 1 := hBridge41.trans hBridge40
  have hInteger43 : (27 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS26.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (229527797 : Int) * 1099511627776 = (229527797 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo) = N3.frac (229527797) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704567990231 : Int) * 1099511627776 + (229527797 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774933066299450985545728 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS26.v.lo + (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo)) = N3.frac (774933066299450985545728) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704797518028 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774933066299450985545728 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774933066299450985545728 : Int) * 1099511627776 < ((704797518028 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS26.v.lo + (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo))) = N3.frac (704797518028) 1099511627776 := FourierCross.rdnCert (704797518028 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (114763899 : Int) * 549755813888 = (114763899 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi) = N3.frac (114763899) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704567990259 : Int) * 549755813888 + (114763899 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387466533165668411375616 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS26.v.hi + (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi)) = N3.frac (387466533165668411375616) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704797518057 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387466533165668411375616 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger66 : (387466533165668411375616 : Int) * 1099511627776 ≤ (704797518057 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS26.v.hi + (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi))) = N3.frac (704797518057) 1099511627776 := FourierCross.rupCert (704797518057 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (229527797 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS26.d.lo + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS26.d.lo + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (114763899 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS26.d.hi + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS26.d.hi + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS26.c1 = q11LiteralEndpoint0082FS27.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS26.c1) - q11LiteralEndpoint0082FS26.c0) = q11LiteralEndpoint0082FS27.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS26.s1 = q11LiteralEndpoint0082FS27.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS26.s1) - q11LiteralEndpoint0082FS26.s0) = q11LiteralEndpoint0082FS27.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704797518028 : Int) * 274877906944 = (176199379507 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS26.v.lo + (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).lo))) = q11LiteralEndpoint0082FS27.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger92 hInteger93
  have hInteger95 : (704797518057 : Int) * 1099511627776 = (704797518057 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS26.v.hi + (q11LiteralEndpoint0082FS26.c1 * (q11BTab.getD 26 (pt 0)).hi))) = q11LiteralEndpoint0082FS27.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS26.d.lo + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).lo))) = q11LiteralEndpoint0082FS27.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS26.d.hi + (((((26 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS26.s1) * (q11BTab.getD 26 (pt 0)).hi))) = q11LiteralEndpoint0082FS27.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS28 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((352383487523 : Rat) / 549755813888), ((176191743769 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS28_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 28 = q11LiteralEndpoint0082FS28 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 27 q11LiteralEndpoint0082FS27 q11LiteralEndpoint0082FS28
    q11LiteralEndpoint0082FS27_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS28.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS28.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS28.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS28.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS28.v.lo = N3.frac (352383487523) 549755813888 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS28.v.hi = N3.frac (176191743769) 274877906944 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS28.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS28.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS27.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS27.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS27.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS27.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS27.v.lo = N3.frac (176199379507) 274877906944 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS27.v.hi = N3.frac (704797518057) 1099511627776 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS27.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS27.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS27, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-15271491 : Rat) / 549755813888) = N3.frac (-15271491) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 27 (pt 0)).lo = ((-15271491 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 27 (pt 0)).lo = N3.frac (-15271491) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-30542981 : Rat) / 1099511627776) = N3.frac (-30542981) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 27 (pt 0)).hi = ((-30542981 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 27 (pt 0)).hi = N3.frac (-30542981) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS27.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS27.c1) - q11LiteralEndpoint0082FS27.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS27.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS27.s1) - q11LiteralEndpoint0082FS27.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (27 : Nat) + 1 = 28 := by decide +kernel
  have hBridge40 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (28 : Int)
  have hBridge41 : (((27 : Nat) : Rat) + 1) = (28 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((27 : Nat) : Rat) + 1) = N3.frac (28) 1 := hBridge41.trans hBridge40
  have hInteger43 : (28 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS27.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-15271491 : Int) * 549755813888 = (-15271491 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo) = N3.frac (-15271491) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((176199379507 : Int) * 549755813888 + (-15271491 : Int) * 274877906944) * ((1 * 2 ^ 77 : Nat) : Int) = (96862435491949379059712 : Int) * 274877906944 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS27.v.lo + (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo)) = N3.frac (96862435491949379059712) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704766975046 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96862435491949379059712 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96862435491949379059712 : Int) * 1099511627776 < ((704766975046 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS27.v.lo + (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo))) = N3.frac (704766975046) 1099511627776 := FourierCross.rdnCert (704766975046 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-30542981 : Int) * 1099511627776 = (-30542981 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi) = N3.frac (-30542981) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((704797518057 : Int) * 1099511627776 + (-30542981 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774899483968580381310976 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS27.v.hi + (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi)) = N3.frac (774899483968580381310976) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704766975076 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774899483968580381310976 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (774899483968580381310976 : Int) * 1099511627776 ≤ (704766975076 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS27.v.hi + (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi))) = N3.frac (704766975076) 1099511627776 := FourierCross.rupCert (704766975076 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-15271491 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS27.d.lo + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS27.d.lo + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-30542981 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS27.d.hi + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS27.d.hi + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS27.c1 = q11LiteralEndpoint0082FS28.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS27.c1) - q11LiteralEndpoint0082FS27.c0) = q11LiteralEndpoint0082FS28.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS27.s1 = q11LiteralEndpoint0082FS28.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS27.s1) - q11LiteralEndpoint0082FS27.s0) = q11LiteralEndpoint0082FS28.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704766975046 : Int) * 549755813888 = (352383487523 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS27.v.lo + (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).lo))) = q11LiteralEndpoint0082FS28.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger48 hInteger93
  have hInteger95 : (704766975076 : Int) * 274877906944 = (176191743769 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS27.v.hi + (q11LiteralEndpoint0082FS27.c1 * (q11BTab.getD 27 (pt 0)).hi))) = q11LiteralEndpoint0082FS28.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger51 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS27.d.lo + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).lo))) = q11LiteralEndpoint0082FS28.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS27.d.hi + (((((27 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS27.s1) * (q11BTab.getD 27 (pt 0)).hi))) = q11LiteralEndpoint0082FS28.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS29 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704529407575 : Rat) / 1099511627776), ((352264703803 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS29_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 29 = q11LiteralEndpoint0082FS29 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 28 q11LiteralEndpoint0082FS28 q11LiteralEndpoint0082FS29
    q11LiteralEndpoint0082FS28_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS29.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS29.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS29.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS29.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS29.v.lo = N3.frac (704529407575) 1099511627776 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS29.v.hi = N3.frac (352264703803) 549755813888 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS29.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS29.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS28.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS28.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS28.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS28.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS28.v.lo = N3.frac (352383487523) 549755813888 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS28.v.hi = N3.frac (176191743769) 274877906944 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS28.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS28.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS28, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-237567471 : Rat) / 1099511627776) = N3.frac (-237567471) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 28 (pt 0)).lo = ((-237567471 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 28 (pt 0)).lo = N3.frac (-237567471) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-118783735 : Rat) / 549755813888) = N3.frac (-118783735) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 28 (pt 0)).hi = ((-118783735 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 28 (pt 0)).hi = N3.frac (-118783735) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS28.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS28.c1) - q11LiteralEndpoint0082FS28.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS28.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS28.s1) - q11LiteralEndpoint0082FS28.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (28 : Nat) + 1 = 29 := by decide +kernel
  have hBridge40 : (29 : Rat) = N3.frac (29) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (29 : Int)
  have hBridge41 : (((28 : Nat) : Rat) + 1) = (29 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((28 : Nat) : Rat) + 1) = N3.frac (29) 1 := hBridge41.trans hBridge40
  have hInteger43 : (29 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS28.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-237567471 : Int) * 1099511627776 = (-237567471 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo) = N3.frac (-237567471) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((352383487523 : Int) * 1099511627776 + (-237567471 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (387319137869424597401600 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS28.v.lo + (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo)) = N3.frac (387319137869424597401600) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704529407575 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387319137869424597401600 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387319137869424597401600 : Int) * 1099511627776 < ((704529407575 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS28.v.lo + (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo))) = N3.frac (704529407575) 1099511627776 := FourierCross.rdnCert (704529407575 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (-118783735 : Int) * 549755813888 = (-118783735 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi) = N3.frac (-118783735) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((176191743769 : Int) * 549755813888 + (-118783735 : Int) * 274877906944) * ((1 * 2 ^ 77 : Nat) : Int) = (96829784471616756908032 : Int) * 274877906944 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS28.v.hi + (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi)) = N3.frac (96829784471616756908032) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger51 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704529407606 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (96829784471616756908032 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger67 : (96829784471616756908032 : Int) * 1099511627776 ≤ (704529407606 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS28.v.hi + (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi))) = N3.frac (704529407606) 1099511627776 := FourierCross.rupCert (704529407606 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-237567471 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS28.d.lo + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS28.d.lo + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-118783735 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS28.d.hi + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS28.d.hi + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS28.c1 = q11LiteralEndpoint0082FS29.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS28.c1) - q11LiteralEndpoint0082FS28.c0) = q11LiteralEndpoint0082FS29.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS28.s1 = q11LiteralEndpoint0082FS29.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS28.s1) - q11LiteralEndpoint0082FS28.s0) = q11LiteralEndpoint0082FS29.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704529407575 : Int) * 1099511627776 = (704529407575 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS28.v.lo + (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).lo))) = q11LiteralEndpoint0082FS29.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger93
  have hInteger95 : (704529407606 : Int) * 549755813888 = (352264703803 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS28.v.hi + (q11LiteralEndpoint0082FS28.c1 * (q11BTab.getD 28 (pt 0)).hi))) = q11LiteralEndpoint0082FS29.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger51 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS28.d.lo + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).lo))) = q11LiteralEndpoint0082FS29.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS28.d.hi + (((((28 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS28.s1) * (q11BTab.getD 28 (pt 0)).hi))) = q11LiteralEndpoint0082FS29.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS30 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((352119576683 : Rat) / 549755813888), ((352119576699 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS30_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 30 = q11LiteralEndpoint0082FS30 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 29 q11LiteralEndpoint0082FS29 q11LiteralEndpoint0082FS30
    q11LiteralEndpoint0082FS29_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS30.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS30.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS30.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS30.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS30.v.lo = N3.frac (352119576683) 549755813888 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS30.v.hi = N3.frac (352119576699) 549755813888 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS30.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS30.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS29.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS29.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS29.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS29.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS29.v.lo = N3.frac (704529407575) 1099511627776 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS29.v.hi = N3.frac (352264703803) 549755813888 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS29.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS29.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS29, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-290254209 : Rat) / 1099511627776) = N3.frac (-290254209) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 29 (pt 0)).lo = ((-290254209 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 29 (pt 0)).lo = N3.frac (-290254209) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-2267611 : Rat) / 8589934592) = N3.frac (-2267611) 8589934592 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 29 (pt 0)).hi = ((-2267611 : Rat) / 8589934592) := by rfl
  have hBridge27 : (q11BTab.getD 29 (pt 0)).hi = N3.frac (-2267611) 8589934592 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS29.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS29.c1) - q11LiteralEndpoint0082FS29.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS29.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS29.s1) - q11LiteralEndpoint0082FS29.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (29 : Nat) + 1 = 30 := by decide +kernel
  have hBridge40 : (30 : Rat) = N3.frac (30) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (30 : Int)
  have hBridge41 : (((29 : Nat) : Rat) + 1) = (30 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((29 : Nat) : Rat) + 1) = N3.frac (30) 1 := hBridge41.trans hBridge40
  have hInteger43 : (30 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS29.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-290254209 : Int) * 1099511627776 = (-290254209 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo) = N3.frac (-290254209) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704529407575 : Int) * 1099511627776 + (-290254209 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774319137861042769494016 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS29.v.lo + (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo)) = N3.frac (774319137861042769494016) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704239153366 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774319137861042769494016 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774319137861042769494016 : Int) * 1099511627776 < ((704239153366 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS29.v.lo + (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo))) = N3.frac (704239153366) 1099511627776 := FourierCross.rdnCert (704239153366 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-2267611 : Int) * 8589934592 = (-2267611 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi) = N3.frac (-2267611) 8589934592 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((352264703803 : Int) * 8589934592 + (-2267611 : Int) * 549755813888) * ((1 * 2 ^ 72 : Nat) : Int) = (3024684132407137271808 : Int) * 549755813888 * 8589934592 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS29.v.hi + (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi)) = N3.frac (3024684132407137271808) ((1 * 2 ^ 72 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger58 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 72) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704239153398 : Int) - 1) * ((1 * 2 ^ 72 : Nat) : Int) < (3024684132407137271808 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4722366482869645213695 rfl
  have hInteger67 : (3024684132407137271808 : Int) * 1099511627776 ≤ (704239153398 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS29.v.hi + (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi))) = N3.frac (704239153398) 1099511627776 := FourierCross.rupCert (704239153398 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-290254209 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS29.d.lo + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS29.d.lo + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-2267611 : Int) * 8589934592 = (0 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge80 : (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi) = N3.frac (0) 8589934592 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger79)
  have hInteger81 : ((0 : Int) * 8589934592 + (0 : Int) * 1) * 8589934592 = (0 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS29.d.hi + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi)) = N3.frac (0) 8589934592 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger81)
  have hInteger83 : 0 < (8589934592 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 8589934592 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 8589934592 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS29.d.hi + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS29.c1 = q11LiteralEndpoint0082FS30.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS29.c1) - q11LiteralEndpoint0082FS29.c0) = q11LiteralEndpoint0082FS30.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS29.s1 = q11LiteralEndpoint0082FS30.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS29.s1) - q11LiteralEndpoint0082FS29.s0) = q11LiteralEndpoint0082FS30.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704239153366 : Int) * 549755813888 = (352119576683 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS29.v.lo + (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).lo))) = q11LiteralEndpoint0082FS30.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger61 hInteger93
  have hInteger95 : (704239153398 : Int) * 549755813888 = (352119576699 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS29.v.hi + (q11LiteralEndpoint0082FS29.c1 * (q11BTab.getD 29 (pt 0)).hi))) = q11LiteralEndpoint0082FS30.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger61 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS29.d.lo + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).lo))) = q11LiteralEndpoint0082FS30.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS29.d.hi + (((((29 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS29.s1) * (q11BTab.getD 29 (pt 0)).hi))) = q11LiteralEndpoint0082FS30.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS31 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((176013698079 : Rat) / 274877906944), ((704054792349 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS31_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 31 = q11LiteralEndpoint0082FS31 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 30 q11LiteralEndpoint0082FS30 q11LiteralEndpoint0082FS31
    q11LiteralEndpoint0082FS30_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS31.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS31.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS31.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS31.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS31.v.lo = N3.frac (176013698079) 274877906944 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS31.v.hi = N3.frac (704054792349) 1099511627776 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS31.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS31.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS30.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS30.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS30.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS30.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS30.v.lo = N3.frac (352119576683) 549755813888 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS30.v.hi = N3.frac (352119576699) 549755813888 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS30.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS30.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS30, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-92180525 : Rat) / 549755813888) = N3.frac (-92180525) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 30 (pt 0)).lo = ((-92180525 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 30 (pt 0)).lo = N3.frac (-92180525) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-184361049 : Rat) / 1099511627776) = N3.frac (-184361049) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 30 (pt 0)).hi = ((-184361049 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 30 (pt 0)).hi = N3.frac (-184361049) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS30.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS30.c1) - q11LiteralEndpoint0082FS30.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS30.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS30.s1) - q11LiteralEndpoint0082FS30.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (30 : Nat) + 1 = 31 := by decide +kernel
  have hBridge40 : (31 : Rat) = N3.frac (31) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (31 : Int)
  have hBridge41 : (((30 : Nat) : Rat) + 1) = (31 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((30 : Nat) : Rat) + 1) = N3.frac (31) 1 := hBridge41.trans hBridge40
  have hInteger43 : (31 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS30.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-92180525 : Int) * 549755813888 = (-92180525 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo) = N3.frac (-92180525) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((352119576683 : Int) * 549755813888 + (-92180525 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (193529107685714694242304 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS30.v.lo + (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo)) = N3.frac (193529107685714694242304) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704054792316 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193529107685714694242304 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (193529107685714694242304 : Int) * 1099511627776 < ((704054792316 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS30.v.lo + (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo))) = N3.frac (704054792316) 1099511627776 := FourierCross.rdnCert (704054792316 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-184361049 : Int) * 1099511627776 = (-184361049 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi) = N3.frac (-184361049) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((352119576699 : Int) * 1099511627776 + (-184361049 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (387058215389571330342912 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS30.v.hi + (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi)) = N3.frac (387058215389571330342912) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704054792349 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387058215389571330342912 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger66 : (387058215389571330342912 : Int) * 1099511627776 ≤ (704054792349 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS30.v.hi + (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi))) = N3.frac (704054792349) 1099511627776 := FourierCross.rupCert (704054792349 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-92180525 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS30.d.lo + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS30.d.lo + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-184361049 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS30.d.hi + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS30.d.hi + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS30.c1 = q11LiteralEndpoint0082FS31.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS30.c1) - q11LiteralEndpoint0082FS30.c0) = q11LiteralEndpoint0082FS31.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS30.s1 = q11LiteralEndpoint0082FS31.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS30.s1) - q11LiteralEndpoint0082FS30.s0) = q11LiteralEndpoint0082FS31.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704054792316 : Int) * 274877906944 = (176013698079 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS30.v.lo + (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).lo))) = q11LiteralEndpoint0082FS31.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger58 hInteger92 hInteger93
  have hInteger95 : (704054792349 : Int) * 1099511627776 = (704054792349 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS30.v.hi + (q11LiteralEndpoint0082FS30.c1 * (q11BTab.getD 30 (pt 0)).hi))) = q11LiteralEndpoint0082FS31.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger58 hInteger58 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS30.d.lo + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).lo))) = q11LiteralEndpoint0082FS31.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger58 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS30.d.hi + (((((30 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS30.s1) * (q11BTab.getD 30 (pt 0)).hi))) = q11LiteralEndpoint0082FS31.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger58 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩

end Li2Lean.P0.Q11Data
end
