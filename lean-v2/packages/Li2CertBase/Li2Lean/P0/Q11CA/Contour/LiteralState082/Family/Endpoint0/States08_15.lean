/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States00_07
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
def q11LiteralEndpoint0082FS08 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((699461753545 : Rat) / 1099511627776), ((349730876777 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS08_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 8 = q11LiteralEndpoint0082FS08 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 7 q11LiteralEndpoint0082FS07 q11LiteralEndpoint0082FS08
    q11LiteralEndpoint0082FS07_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS08.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS08.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS08.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS08.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS08.v.lo = N3.frac (699461753545) 1099511627776 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS08.v.hi = N3.frac (349730876777) 549755813888 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS08.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS08.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS07.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS07.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS07.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS07.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS07.v.lo = N3.frac (700870519663) 1099511627776 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS07.v.hi = N3.frac (700870519671) 1099511627776 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS07.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS07.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-704383059 : Rat) / 549755813888) = N3.frac (-704383059) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 7 (pt 0)).lo = ((-704383059 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 7 (pt 0)).lo = N3.frac (-704383059) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-1408766117 : Rat) / 1099511627776) = N3.frac (-1408766117) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 7 (pt 0)).hi = ((-1408766117 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 7 (pt 0)).hi = N3.frac (-1408766117) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS07.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS07.c1) - q11LiteralEndpoint0082FS07.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS07.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS07.s1) - q11LiteralEndpoint0082FS07.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (7 : Nat) + 1 = 8 := by decide +kernel
  have hBridge40 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (8 : Int)
  have hBridge41 : (((7 : Nat) : Rat) + 1) = (8 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((7 : Nat) : Rat) + 1) = N3.frac (8) 1 := hBridge41.trans hBridge40
  have hInteger43 : (8 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS07.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-704383059 : Int) * 549755813888 = (-704383059 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo) = N3.frac (-704383059) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((700870519663 : Int) * 549755813888 + (-704383059 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (384533165603659144232960 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS07.v.lo + (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo)) = N3.frac (384533165603659144232960) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (699461753545 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (384533165603659144232960 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (384533165603659144232960 : Int) * 1099511627776 < ((699461753545 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS07.v.lo + (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo))) = N3.frac (699461753545) 1099511627776 := FourierCross.rdnCert (699461753545 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (-1408766117 : Int) * 1099511627776 = (-1408766117 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi) = N3.frac (-1408766117) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((700870519671 : Int) * 1099511627776 + (-1408766117 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (769066331217213893115904 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS07.v.hi + (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi)) = N3.frac (769066331217213893115904) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((699461753554 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (769066331217213893115904 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (769066331217213893115904 : Int) * 1099511627776 ≤ (699461753554 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS07.v.hi + (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi))) = N3.frac (699461753554) 1099511627776 := FourierCross.rupCert (699461753554 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-704383059 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS07.d.lo + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS07.d.lo + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-1408766117 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS07.d.hi + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS07.d.hi + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS07.c1 = q11LiteralEndpoint0082FS08.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS07.c1) - q11LiteralEndpoint0082FS07.c0) = q11LiteralEndpoint0082FS08.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS07.s1 = q11LiteralEndpoint0082FS08.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS07.s1) - q11LiteralEndpoint0082FS07.s0) = q11LiteralEndpoint0082FS08.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (699461753545 : Int) * 1099511627776 = (699461753545 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS07.v.lo + (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo))) = q11LiteralEndpoint0082FS08.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (699461753554 : Int) * 549755813888 = (349730876777 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpoint0082FS07.v.hi + (q11LiteralEndpoint0082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi))) = q11LiteralEndpoint0082FS08.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger48 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpoint0082FS07.d.lo + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo))) = q11LiteralEndpoint0082FS08.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpoint0082FS07.d.hi + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi))) = q11LiteralEndpoint0082FS08.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpoint0082FS09 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((701350558839 : Rat) / 1099511627776), ((701350558849 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS09_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 9 = q11LiteralEndpoint0082FS09 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 8 q11LiteralEndpoint0082FS08 q11LiteralEndpoint0082FS09
    q11LiteralEndpoint0082FS08_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS09.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS09.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS09.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS09.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS09.v.lo = N3.frac (701350558839) 1099511627776 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS09.v.hi = N3.frac (701350558849) 1099511627776 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS09.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS09.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS08.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS08.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS08.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS08.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS08.v.lo = N3.frac (699461753545) 1099511627776 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS08.v.hi = N3.frac (349730876777) 549755813888 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS08.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS08.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((944402647 : Rat) / 549755813888) = N3.frac (944402647) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 8 (pt 0)).lo = ((944402647 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 8 (pt 0)).lo = N3.frac (944402647) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((1888805295 : Rat) / 1099511627776) = N3.frac (1888805295) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 8 (pt 0)).hi = ((1888805295 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 8 (pt 0)).hi = N3.frac (1888805295) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS08.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS08.c1) - q11LiteralEndpoint0082FS08.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS08.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS08.s1) - q11LiteralEndpoint0082FS08.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (8 : Nat) + 1 = 9 := by decide +kernel
  have hBridge40 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (9 : Int)
  have hBridge41 : (((8 : Nat) : Rat) + 1) = (9 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((8 : Nat) : Rat) + 1) = N3.frac (9) 1 := hBridge41.trans hBridge40
  have hInteger43 : (9 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS08.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (944402647 : Int) * 549755813888 = (944402647 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo) = N3.frac (944402647) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((699461753545 : Int) * 549755813888 + (944402647 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (385571547295338077356032 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS08.v.lo + (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo)) = N3.frac (385571547295338077356032) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (701350558839 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (385571547295338077356032 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (385571547295338077356032 : Int) * 1099511627776 < ((701350558839 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS08.v.lo + (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo))) = N3.frac (701350558839) 1099511627776 := FourierCross.rdnCert (701350558839 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (1888805295 : Int) * 1099511627776 = (1888805295 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi) = N3.frac (1888805295) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : ((349730876777 : Int) * 1099511627776 + (1888805295 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (385571547300835635494912 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge62 : (q11LiteralEndpoint0082FS08.v.hi + (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi)) = N3.frac (385571547300835635494912) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger51 hInteger52 hInteger61)
  have hInteger63 : ((701350558849 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (385571547300835635494912 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger64 : (385571547300835635494912 : Int) * 1099511627776 ≤ (701350558849 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge65 : (rup (q11LiteralEndpoint0082FS08.v.hi + (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi))) = N3.frac (701350558849) 1099511627776 := FourierCross.rupCert (701350558849 : Int) hInteger55 hBridge62 hInteger63 hInteger64
  have hInteger66 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge67 : (0 : Rat) ≤ ((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger66
  have hInteger68 : (0 : Int) * (944402647 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge69 : (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger70 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (q11LiteralEndpoint0082FS08.d.lo + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge69).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger73 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge75 : (rdn (q11LiteralEndpoint0082FS08.d.lo + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger72 hBridge71 hInteger73 hInteger74
  have hInteger76 : (0 : Int) * (1888805295 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge77 : (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger76)
  have hInteger78 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (q11LiteralEndpoint0082FS08.d.hi + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge77).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger81 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger82 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpoint0082FS08.d.hi + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger80 hBridge79 hInteger81 hInteger82
  have hInteger84 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpoint0082FS08.c1 = q11LiteralEndpoint0082FS09.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hBridge86 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS08.c1) - q11LiteralEndpoint0082FS08.c0) = q11LiteralEndpoint0082FS09.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger87 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS08.s1 = q11LiteralEndpoint0082FS09.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS08.s1) - q11LiteralEndpoint0082FS08.s0) = q11LiteralEndpoint0082FS09.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (701350558839 : Int) * 1099511627776 = (701350558839 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpoint0082FS08.v.lo + (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo))) = q11LiteralEndpoint0082FS09.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger90
  have hInteger92 : (701350558849 : Int) * 1099511627776 = (701350558849 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS08.v.hi + (q11LiteralEndpoint0082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi))) = q11LiteralEndpoint0082FS09.v.hi := by simpa only [hBridge65, hBridge6] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS08.d.lo + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo))) = q11LiteralEndpoint0082FS09.d.lo := by simpa only [hBridge75, hBridge7] using N3.eq hInteger51 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS08.d.hi + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi))) = q11LiteralEndpoint0082FS09.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger51 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge67]
  exact ⟨hBridge85, hBridge86, hBridge88, hBridge89, hBridge91, hBridge93, hBridge95, hBridge96⟩
def q11LiteralEndpoint0082FS10 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704194013209 : Rat) / 1099511627776), ((176048503305 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS10_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 10 = q11LiteralEndpoint0082FS10 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 9 q11LiteralEndpoint0082FS09 q11LiteralEndpoint0082FS10
    q11LiteralEndpoint0082FS09_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS10.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS10.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS10.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS10.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS10.v.lo = N3.frac (704194013209) 1099511627776 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS10.v.hi = N3.frac (176048503305) 274877906944 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS10.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS10.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS09.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS09.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS09.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS09.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS09.v.lo = N3.frac (701350558839) 1099511627776 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS09.v.hi = N3.frac (701350558849) 1099511627776 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS09.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS09.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((1421727185 : Rat) / 549755813888) = N3.frac (1421727185) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 9 (pt 0)).lo = ((1421727185 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 9 (pt 0)).lo = N3.frac (1421727185) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((2843454371 : Rat) / 1099511627776) = N3.frac (2843454371) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 9 (pt 0)).hi = ((2843454371 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 9 (pt 0)).hi = N3.frac (2843454371) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS09.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS09.c1) - q11LiteralEndpoint0082FS09.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS09.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS09.s1) - q11LiteralEndpoint0082FS09.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (9 : Nat) + 1 = 10 := by decide +kernel
  have hBridge40 : (10 : Rat) = N3.frac (10) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (10 : Int)
  have hBridge41 : (((9 : Nat) : Rat) + 1) = (10 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((9 : Nat) : Rat) + 1) = N3.frac (10) 1 := hBridge41.trans hBridge40
  have hInteger43 : (10 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS09.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (1421727185 : Int) * 549755813888 = (1421727185 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo) = N3.frac (1421727185) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((701350558839 : Int) * 549755813888 + (1421727185 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387134752866770817646592 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS09.v.lo + (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo)) = N3.frac (387134752866770817646592) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704194013209 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387134752866770817646592 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387134752866770817646592 : Int) * 1099511627776 < ((704194013209 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS09.v.lo + (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo))) = N3.frac (704194013209) 1099511627776 := FourierCross.rdnCert (704194013209 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (2843454371 : Int) * 1099511627776 = (2843454371 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi) = N3.frac (2843454371) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((701350558849 : Int) * 1099511627776 + (2843454371 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774269505745636263198720 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS09.v.hi + (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi)) = N3.frac (774269505745636263198720) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704194013220 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774269505745636263198720 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774269505745636263198720 : Int) * 1099511627776 ≤ (704194013220 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS09.v.hi + (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi))) = N3.frac (704194013220) 1099511627776 := FourierCross.rupCert (704194013220 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (1421727185 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS09.d.lo + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS09.d.lo + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (2843454371 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS09.d.hi + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS09.d.hi + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS09.c1 = q11LiteralEndpoint0082FS10.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS09.c1) - q11LiteralEndpoint0082FS09.c0) = q11LiteralEndpoint0082FS10.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS09.s1 = q11LiteralEndpoint0082FS10.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS09.s1) - q11LiteralEndpoint0082FS09.s0) = q11LiteralEndpoint0082FS10.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (704194013209 : Int) * 1099511627776 = (704194013209 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS09.v.lo + (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo))) = q11LiteralEndpoint0082FS10.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (704194013220 : Int) * 274877906944 = (176048503305 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS09.v.hi + (q11LiteralEndpoint0082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi))) = q11LiteralEndpoint0082FS10.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger94 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS09.d.lo + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo))) = q11LiteralEndpoint0082FS10.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS09.d.hi + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi))) = q11LiteralEndpoint0082FS10.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS11 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((44132099677 : Rat) / 68719476736), ((176528398711 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS11_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 11 = q11LiteralEndpoint0082FS11 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 10 q11LiteralEndpoint0082FS10 q11LiteralEndpoint0082FS11
    q11LiteralEndpoint0082FS10_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS11.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS11.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS11.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS11.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS11.v.lo = N3.frac (44132099677) 68719476736 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS11.v.hi = N3.frac (176528398711) 274877906944 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS11.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS11.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS10.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS10.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS10.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS10.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS10.v.lo = N3.frac (704194013209) 1099511627776 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS10.v.hi = N3.frac (176048503305) 274877906944 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS10.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS10.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((1919581623 : Rat) / 1099511627776) = N3.frac (1919581623) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 10 (pt 0)).lo = ((1919581623 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 10 (pt 0)).lo = N3.frac (1919581623) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((239947703 : Rat) / 137438953472) = N3.frac (239947703) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 10 (pt 0)).hi = ((239947703 : Rat) / 137438953472) := by rfl
  have hBridge27 : (q11BTab.getD 10 (pt 0)).hi = N3.frac (239947703) 137438953472 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS10.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS10.c1) - q11LiteralEndpoint0082FS10.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS10.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS10.s1) - q11LiteralEndpoint0082FS10.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (10 : Nat) + 1 = 11 := by decide +kernel
  have hBridge40 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (11 : Int)
  have hBridge41 : (((10 : Nat) : Rat) + 1) = (11 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((10 : Nat) : Rat) + 1) = N3.frac (11) 1 := hBridge41.trans hBridge40
  have hInteger43 : (11 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS10.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (1919581623 : Int) * 1099511627776 = (1919581623 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo) = N3.frac (1919581623) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704194013209 : Int) * 1099511627776 + (1919581623 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (776380108048495261253632 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS10.v.lo + (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo)) = N3.frac (776380108048495261253632) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (706113594832 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (776380108048495261253632 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (776380108048495261253632 : Int) * 1099511627776 < ((706113594832 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS10.v.lo + (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo))) = N3.frac (706113594832) 1099511627776 := FourierCross.rdnCert (706113594832 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (239947703 : Int) * 137438953472 = (239947703 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi) = N3.frac (239947703) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 75 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((176048503305 : Int) * 137438953472 + (239947703 : Int) * 274877906944) * ((1 * 2 ^ 75 : Nat) : Int) = (24261878376927793774592 : Int) * 274877906944 * 137438953472 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS10.v.hi + (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi)) = N3.frac (24261878376927793774592) ((1 * 2 ^ 75 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger58 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 75) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((706113594844 : Int) - 1) * ((1 * 2 ^ 75 : Nat) : Int) < (24261878376927793774592 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37778931862957161709567 rfl
  have hInteger67 : (24261878376927793774592 : Int) * 1099511627776 ≤ (706113594844 : Int) * ((1 * 2 ^ 75 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS10.v.hi + (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi))) = N3.frac (706113594844) 1099511627776 := FourierCross.rupCert (706113594844 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (1919581623 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS10.d.lo + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS10.d.lo + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (239947703 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge80 : (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger79)
  have hInteger81 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS10.d.hi + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger81)
  have hInteger83 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 137438953472 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 137438953472 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS10.d.hi + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS10.c1 = q11LiteralEndpoint0082FS11.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS10.c1) - q11LiteralEndpoint0082FS10.c0) = q11LiteralEndpoint0082FS11.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS10.s1 = q11LiteralEndpoint0082FS11.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS10.s1) - q11LiteralEndpoint0082FS10.s0) = q11LiteralEndpoint0082FS11.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger94 : (706113594832 : Int) * 68719476736 = (44132099677 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS10.v.lo + (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo))) = q11LiteralEndpoint0082FS11.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger93 hInteger94
  have hInteger96 : (706113594844 : Int) * 274877906944 = (176528398711 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS10.v.hi + (q11LiteralEndpoint0082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi))) = q11LiteralEndpoint0082FS11.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger61 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS10.d.lo + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo))) = q11LiteralEndpoint0082FS11.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS10.d.hi + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi))) = q11LiteralEndpoint0082FS11.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpoint0082FS12 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((706394912297 : Rat) / 1099511627776), ((353197456155 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS12_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 12 = q11LiteralEndpoint0082FS12 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 11 q11LiteralEndpoint0082FS11 q11LiteralEndpoint0082FS12
    q11LiteralEndpoint0082FS11_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS12.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS12.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS12.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS12.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS12.v.lo = N3.frac (706394912297) 1099511627776 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS12.v.hi = N3.frac (353197456155) 549755813888 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS12.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS12.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS11.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS11.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS11.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS11.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS11.v.lo = N3.frac (44132099677) 68719476736 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS11.v.hi = N3.frac (176528398711) 274877906944 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS11.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS11.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((281317465 : Rat) / 1099511627776) = N3.frac (281317465) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 11 (pt 0)).lo = ((281317465 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 11 (pt 0)).lo = N3.frac (281317465) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((140658733 : Rat) / 549755813888) = N3.frac (140658733) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 11 (pt 0)).hi = ((140658733 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 11 (pt 0)).hi = N3.frac (140658733) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS11.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS11.c1) - q11LiteralEndpoint0082FS11.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS11.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS11.s1) - q11LiteralEndpoint0082FS11.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (11 : Nat) + 1 = 12 := by decide +kernel
  have hBridge40 : (12 : Rat) = N3.frac (12) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (12 : Int)
  have hBridge41 : (((11 : Nat) : Rat) + 1) = (12 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((11 : Nat) : Rat) + 1) = N3.frac (12) 1 := hBridge41.trans hBridge40
  have hInteger43 : (12 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS11.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (281317465 : Int) * 1099511627776 = (281317465 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo) = N3.frac (281317465) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((44132099677 : Int) * 1099511627776 + (281317465 : Int) * 68719476736) * ((1 * 2 ^ 76 : Nat) : Int) = (48543088742022451822592 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS11.v.lo + (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo)) = N3.frac (48543088742022451822592) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (706394912297 : Int) * ((1 * 2 ^ 76 : Nat) : Int) ≤ (48543088742022451822592 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (48543088742022451822592 : Int) * 1099511627776 < ((706394912297 : Int) + 1) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS11.v.lo + (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo))) = N3.frac (706394912297) 1099511627776 := FourierCross.rdnCert (706394912297 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (140658733 : Int) * 549755813888 = (140658733 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi) = N3.frac (140658733) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((176528398711 : Int) * 549755813888 + (140658733 : Int) * 274877906944) * ((1 * 2 ^ 77 : Nat) : Int) = (97086177485831610040320 : Int) * 274877906944 * 549755813888 := rfl
  have hBridge65 : (q11LiteralEndpoint0082FS11.v.hi + (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi)) = N3.frac (97086177485831610040320) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger59 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((706394912310 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (97086177485831610040320 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger68 : (97086177485831610040320 : Int) * 1099511627776 ≤ (706394912310 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpoint0082FS11.v.hi + (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi))) = N3.frac (706394912310) 1099511627776 := FourierCross.rupCert (706394912310 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger70
  have hInteger72 : (0 : Int) * (281317465 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpoint0082FS11.d.lo + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpoint0082FS11.d.lo + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (140658733 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger80)
  have hInteger82 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge83 : (q11LiteralEndpoint0082FS11.d.hi + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger82)
  have hInteger84 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpoint0082FS11.d.hi + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpoint0082FS11.c1 = q11LiteralEndpoint0082FS12.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hBridge90 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS11.c1) - q11LiteralEndpoint0082FS11.c0) = q11LiteralEndpoint0082FS12.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpoint0082FS11.s1 = q11LiteralEndpoint0082FS12.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS11.s1) - q11LiteralEndpoint0082FS11.s0) = q11LiteralEndpoint0082FS12.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (706394912297 : Int) * 1099511627776 = (706394912297 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS11.v.lo + (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo))) = q11LiteralEndpoint0082FS12.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger94
  have hInteger96 : (706394912310 : Int) * 549755813888 = (353197456155 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS11.v.hi + (q11LiteralEndpoint0082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi))) = q11LiteralEndpoint0082FS12.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger48 hInteger59 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS11.d.lo + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo))) = q11LiteralEndpoint0082FS12.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger48 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS11.d.hi + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi))) = q11LiteralEndpoint0082FS12.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger48 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge71]
  exact ⟨hBridge89, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpoint0082FS13 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((705413206699 : Rat) / 1099511627776), ((705413206713 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS13_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 13 = q11LiteralEndpoint0082FS13 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 12 q11LiteralEndpoint0082FS12 q11LiteralEndpoint0082FS13
    q11LiteralEndpoint0082FS12_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS13.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS13.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS13.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS13.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS13.v.lo = N3.frac (705413206699) 1099511627776 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS13.v.hi = N3.frac (705413206713) 1099511627776 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS13.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS13.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS12.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS12.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS12.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS12.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS12.v.lo = N3.frac (706394912297) 1099511627776 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS12.v.hi = N3.frac (353197456155) 549755813888 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS12.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS12.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-490852799 : Rat) / 549755813888) = N3.frac (-490852799) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 12 (pt 0)).lo = ((-490852799 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 12 (pt 0)).lo = N3.frac (-490852799) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-981705597 : Rat) / 1099511627776) = N3.frac (-981705597) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 12 (pt 0)).hi = ((-981705597 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 12 (pt 0)).hi = N3.frac (-981705597) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS12.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS12.c1) - q11LiteralEndpoint0082FS12.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS12.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS12.s1) - q11LiteralEndpoint0082FS12.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (12 : Nat) + 1 = 13 := by decide +kernel
  have hBridge40 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (13 : Int)
  have hBridge41 : (((12 : Nat) : Rat) + 1) = (13 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((12 : Nat) : Rat) + 1) = N3.frac (13) 1 := hBridge41.trans hBridge40
  have hInteger43 : (13 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS12.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-490852799 : Int) * 549755813888 = (-490852799 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo) = N3.frac (-490852799) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((706394912297 : Int) * 549755813888 + (-490852799 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387805011576152718835712 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS12.v.lo + (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo)) = N3.frac (387805011576152718835712) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (705413206699 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387805011576152718835712 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387805011576152718835712 : Int) * 1099511627776 < ((705413206699 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS12.v.lo + (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo))) = N3.frac (705413206699) 1099511627776 := FourierCross.rdnCert (705413206699 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (-981705597 : Int) * 1099511627776 = (-981705597 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi) = N3.frac (-981705597) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : ((353197456155 : Int) * 1099511627776 + (-981705597 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (387805011583849300230144 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge62 : (q11LiteralEndpoint0082FS12.v.hi + (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi)) = N3.frac (387805011583849300230144) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger51 hInteger52 hInteger61)
  have hInteger63 : ((705413206713 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387805011583849300230144 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger64 : (387805011583849300230144 : Int) * 1099511627776 ≤ (705413206713 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge65 : (rup (q11LiteralEndpoint0082FS12.v.hi + (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi))) = N3.frac (705413206713) 1099511627776 := FourierCross.rupCert (705413206713 : Int) hInteger55 hBridge62 hInteger63 hInteger64
  have hInteger66 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge67 : (0 : Rat) ≤ ((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger66
  have hInteger68 : (0 : Int) * (-490852799 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge69 : (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger70 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (q11LiteralEndpoint0082FS12.d.lo + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge69).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger73 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge75 : (rdn (q11LiteralEndpoint0082FS12.d.lo + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger72 hBridge71 hInteger73 hInteger74
  have hInteger76 : (0 : Int) * (-981705597 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge77 : (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger76)
  have hInteger78 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (q11LiteralEndpoint0082FS12.d.hi + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge77).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger81 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger82 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpoint0082FS12.d.hi + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger80 hBridge79 hInteger81 hInteger82
  have hInteger84 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpoint0082FS12.c1 = q11LiteralEndpoint0082FS13.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hBridge86 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS12.c1) - q11LiteralEndpoint0082FS12.c0) = q11LiteralEndpoint0082FS13.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger87 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS12.s1 = q11LiteralEndpoint0082FS13.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS12.s1) - q11LiteralEndpoint0082FS12.s0) = q11LiteralEndpoint0082FS13.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (705413206699 : Int) * 1099511627776 = (705413206699 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpoint0082FS12.v.lo + (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo))) = q11LiteralEndpoint0082FS13.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger90
  have hInteger92 : (705413206713 : Int) * 1099511627776 = (705413206713 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS12.v.hi + (q11LiteralEndpoint0082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi))) = q11LiteralEndpoint0082FS13.v.hi := by simpa only [hBridge65, hBridge6] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS12.d.lo + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo))) = q11LiteralEndpoint0082FS13.d.lo := by simpa only [hBridge75, hBridge7] using N3.eq hInteger51 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS12.d.hi + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi))) = q11LiteralEndpoint0082FS13.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger51 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge67]
  exact ⟨hBridge85, hBridge86, hBridge88, hBridge89, hBridge91, hBridge93, hBridge95, hBridge96⟩
def q11LiteralEndpoint0082FS14 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704086822349 : Rat) / 1099511627776), ((176021705591 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS14_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 14 = q11LiteralEndpoint0082FS14 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 13 q11LiteralEndpoint0082FS13 q11LiteralEndpoint0082FS14
    q11LiteralEndpoint0082FS13_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS14.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS14.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS14.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS14.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS14.v.lo = N3.frac (704086822349) 1099511627776 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS14.v.hi = N3.frac (176021705591) 274877906944 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS14.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS14.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS13.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS13.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS13.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS13.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS13.v.lo = N3.frac (705413206699) 1099511627776 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS13.v.hi = N3.frac (705413206713) 1099511627776 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS13.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS13.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-663192175 : Rat) / 549755813888) = N3.frac (-663192175) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 13 (pt 0)).lo = ((-663192175 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 13 (pt 0)).lo = N3.frac (-663192175) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-1326384349 : Rat) / 1099511627776) = N3.frac (-1326384349) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 13 (pt 0)).hi = ((-1326384349 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 13 (pt 0)).hi = N3.frac (-1326384349) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS13.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS13.c1) - q11LiteralEndpoint0082FS13.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS13.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS13.s1) - q11LiteralEndpoint0082FS13.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (13 : Nat) + 1 = 14 := by decide +kernel
  have hBridge40 : (14 : Rat) = N3.frac (14) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (14 : Int)
  have hBridge41 : (((13 : Nat) : Rat) + 1) = (14 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((13 : Nat) : Rat) + 1) = N3.frac (14) 1 := hBridge41.trans hBridge40
  have hInteger43 : (14 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS13.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-663192175 : Int) * 549755813888 = (-663192175 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo) = N3.frac (-663192175) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((705413206699 : Int) * 549755813888 + (-663192175 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387075824068290162982912 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS13.v.lo + (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo)) = N3.frac (387075824068290162982912) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704086822349 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387075824068290162982912 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387075824068290162982912 : Int) * 1099511627776 < ((704086822349 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS13.v.lo + (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo))) = N3.frac (704086822349) 1099511627776 := FourierCross.rdnCert (704086822349 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (-1326384349 : Int) * 1099511627776 = (-1326384349 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi) = N3.frac (-1326384349) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((705413206713 : Int) * 1099511627776 + (-1326384349 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774151648153073000382464 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS13.v.hi + (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi)) = N3.frac (774151648153073000382464) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704086822364 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774151648153073000382464 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774151648153073000382464 : Int) * 1099511627776 ≤ (704086822364 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS13.v.hi + (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi))) = N3.frac (704086822364) 1099511627776 := FourierCross.rupCert (704086822364 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-663192175 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS13.d.lo + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS13.d.lo + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-1326384349 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS13.d.hi + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS13.d.hi + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS13.c1 = q11LiteralEndpoint0082FS14.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS13.c1) - q11LiteralEndpoint0082FS13.c0) = q11LiteralEndpoint0082FS14.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS13.s1 = q11LiteralEndpoint0082FS14.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS13.s1) - q11LiteralEndpoint0082FS13.s0) = q11LiteralEndpoint0082FS14.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (704086822349 : Int) * 1099511627776 = (704086822349 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS13.v.lo + (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo))) = q11LiteralEndpoint0082FS14.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (704086822364 : Int) * 274877906944 = (176021705591 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS13.v.hi + (q11LiteralEndpoint0082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi))) = q11LiteralEndpoint0082FS14.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger94 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS13.d.lo + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo))) = q11LiteralEndpoint0082FS14.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS13.d.hi + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi))) = q11LiteralEndpoint0082FS14.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS15 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((21976515531 : Rat) / 34359738368), ((43953031063 : Rat) / 68719476736)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS15_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 15 = q11LiteralEndpoint0082FS15 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 14 q11LiteralEndpoint0082FS14 q11LiteralEndpoint0082FS15
    q11LiteralEndpoint0082FS14_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS15.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS15.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS15.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS15.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS15.v.lo = N3.frac (21976515531) 34359738368 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS15.v.hi = N3.frac (43953031063) 68719476736 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS15.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS15.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS14.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS14.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS14.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS14.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS14.v.lo = N3.frac (704086822349) 1099511627776 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS14.v.hi = N3.frac (176021705591) 274877906944 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS14.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS14.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-838325357 : Rat) / 1099511627776) = N3.frac (-838325357) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 14 (pt 0)).lo = ((-838325357 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 14 (pt 0)).lo = N3.frac (-838325357) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-209581339 : Rat) / 274877906944) = N3.frac (-209581339) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 14 (pt 0)).hi = ((-209581339 : Rat) / 274877906944) := by rfl
  have hBridge27 : (q11BTab.getD 14 (pt 0)).hi = N3.frac (-209581339) 274877906944 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS14.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS14.c1) - q11LiteralEndpoint0082FS14.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS14.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS14.s1) - q11LiteralEndpoint0082FS14.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (14 : Nat) + 1 = 15 := by decide +kernel
  have hBridge40 : (15 : Rat) = N3.frac (15) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (15 : Int)
  have hBridge41 : (((14 : Nat) : Rat) + 1) = (15 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((14 : Nat) : Rat) + 1) = N3.frac (15) 1 := hBridge41.trans hBridge40
  have hInteger43 : (15 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS14.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-838325357 : Int) * 1099511627776 = (-838325357 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo) = N3.frac (-838325357) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704086822349 : Int) * 1099511627776 + (-838325357 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (773229899658699359649792 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS14.v.lo + (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo)) = N3.frac (773229899658699359649792) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (703248496992 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (773229899658699359649792 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (773229899658699359649792 : Int) * 1099511627776 < ((703248496992 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS14.v.lo + (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo))) = N3.frac (703248496992) 1099511627776 := FourierCross.rdnCert (703248496992 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-209581339 : Int) * 274877906944 = (-209581339 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi) = N3.frac (-209581339) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((176021705591 : Int) * 274877906944 + (-209581339 : Int) * 274877906944) * ((1 * 2 ^ 76 : Nat) : Int) = (48326868729768221605888 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS14.v.hi + (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi)) = N3.frac (48326868729768221605888) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger58 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((703248497008 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (48326868729768221605888 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger66 : (48326868729768221605888 : Int) * 1099511627776 ≤ (703248497008 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS14.v.hi + (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi))) = N3.frac (703248497008) 1099511627776 := FourierCross.rupCert (703248497008 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-838325357 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS14.d.lo + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS14.d.lo + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-209581339 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge79 : (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS14.d.hi + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 274877906944 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 274877906944 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS14.d.hi + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS14.c1 = q11LiteralEndpoint0082FS15.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS14.c1) - q11LiteralEndpoint0082FS14.c0) = q11LiteralEndpoint0082FS15.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS14.s1 = q11LiteralEndpoint0082FS15.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS14.s1) - q11LiteralEndpoint0082FS14.s0) = q11LiteralEndpoint0082FS15.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (703248496992 : Int) * 34359738368 = (21976515531 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS14.v.lo + (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo))) = q11LiteralEndpoint0082FS15.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger92 hInteger93
  have hInteger95 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger96 : (703248497008 : Int) * 68719476736 = (43953031063 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS14.v.hi + (q11LiteralEndpoint0082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi))) = q11LiteralEndpoint0082FS15.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger95 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS14.d.lo + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo))) = q11LiteralEndpoint0082FS15.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS14.d.hi + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi))) = q11LiteralEndpoint0082FS15.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger48 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge97, hBridge99, hBridge100⟩

end Li2Lean.P0.Q11Data
end
