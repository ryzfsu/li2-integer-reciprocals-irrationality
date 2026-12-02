/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States00_07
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
def q11LiteralEndpointPi082FS08 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-175888561811 : Rat) / 549755813888), ((-351777123613 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS08_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 8 = q11LiteralEndpointPi082FS08 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 7 q11LiteralEndpointPi082FS07 q11LiteralEndpointPi082FS08
    q11LiteralEndpointPi082FS07_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS08.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS08.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS08.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS08.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS08.v.lo = N3.frac (-175888561811) 549755813888 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS08.v.hi = N3.frac (-351777123613) 1099511627776 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS08.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS08.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS07.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS07.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS07.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS07.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS07.v.lo = N3.frac (-2737252793) 8589934592 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS07.v.hi = N3.frac (-43796044687) 137438953472 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS07.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS07.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-704383059 : Rat) / 549755813888) = N3.frac (-704383059) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 7 (pt 0)).lo = ((-704383059 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 7 (pt 0)).lo = N3.frac (-704383059) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-1408766117 : Rat) / 1099511627776) = N3.frac (-1408766117) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 7 (pt 0)).hi = ((-1408766117 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 7 (pt 0)).hi = N3.frac (-1408766117) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS07.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS07.c1) - q11LiteralEndpointPi082FS07.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS07.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS07.s1) - q11LiteralEndpointPi082FS07.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (7 : Nat) + 1 = 8 := by decide +kernel
  have hBridge41 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (8 : Int)
  have hBridge42 : (((7 : Nat) : Rat) + 1) = (8 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((7 : Nat) : Rat) + 1) = N3.frac (8) 1 := hBridge42.trans hBridge41
  have hInteger44 : (8 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS07.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-704383059 : Int) * 549755813888 = (-704383059 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo) = N3.frac (-704383059) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-2737252793 : Int) * 549755813888 + (-704383059 : Int) * 8589934592) * ((1 * 2 ^ 72 : Nat) : Int) = (-1510871241437439066112 : Int) * 8589934592 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS07.v.lo + (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo)) = N3.frac (-1510871241437439066112) ((1 * 2 ^ 72 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 72) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351777123622 : Int) * ((1 * 2 ^ 72 : Nat) : Int) ≤ (-1510871241437439066112 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-1510871241437439066112 : Int) * 1099511627776 < ((-351777123622 : Int) + 1) * ((1 * 2 ^ 72 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4722366482869645213695 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS07.v.lo + (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo))) = N3.frac (-351777123622) 1099511627776 := FourierCross.rdnCert (-351777123622 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (-1408766117 : Int) * 1099511627776 = (-1408766117 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi) = N3.frac (-1408766117) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger64 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((-43796044687 : Int) * 1099511627776 + (-1408766117 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (-48347879724761099534336 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge66 : (q11LiteralEndpointPi082FS07.v.hi + (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi)) = N3.frac (-48347879724761099534336) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger63 hInteger60 hInteger64 hInteger65)
  have hInteger67 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger68 : ((-351777123613 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (-48347879724761099534336 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger69 : (-48347879724761099534336 : Int) * 1099511627776 ≤ (-351777123613 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge70 : (rup (q11LiteralEndpointPi082FS07.v.hi + (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi))) = N3.frac (-351777123613) 1099511627776 := FourierCross.rupCert (-351777123613 : Int) hInteger67 hBridge66 hInteger68 hInteger69
  have hInteger71 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge72 : (0 : Rat) ≤ ((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger71
  have hInteger73 : (0 : Int) * (-704383059 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge76 : (q11LiteralEndpointPi082FS07.d.lo + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge74).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger75)
  have hInteger77 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger78 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger79 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge80 : (rdn (q11LiteralEndpointPi082FS07.d.lo + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger77 hBridge76 hInteger78 hInteger79
  have hInteger81 : (0 : Int) * (-1408766117 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger81)
  have hInteger83 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge84 : (q11LiteralEndpointPi082FS07.d.hi + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge82).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger83)
  have hInteger85 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger86 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger87 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge88 : (rup (q11LiteralEndpointPi082FS07.d.hi + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger85 hBridge84 hInteger86 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS07.c1 = q11LiteralEndpointPi082FS08.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS07.c1) - q11LiteralEndpointPi082FS07.c0) = q11LiteralEndpointPi082FS08.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger93 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge94 : q11LiteralEndpointPi082FS07.s1 = q11LiteralEndpointPi082FS08.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger93
  have hBridge95 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS07.s1) - q11LiteralEndpointPi082FS07.s0) = q11LiteralEndpointPi082FS08.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger93
  have hInteger96 : (-351777123622 : Int) * 549755813888 = (-175888561811 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS07.v.lo + (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).lo))) = q11LiteralEndpointPi082FS08.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger60 hInteger49 hInteger96
  have hInteger98 : (-351777123613 : Int) * 1099511627776 = (-351777123613 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS07.v.hi + (q11LiteralEndpointPi082FS07.c1 * (q11BTab.getD 7 (pt 0)).hi))) = q11LiteralEndpointPi082FS08.v.hi := by simpa only [hBridge70, hBridge6] using N3.eq hInteger60 hInteger60 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS07.d.lo + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).lo))) = q11LiteralEndpointPi082FS08.d.lo := by simpa only [hBridge80, hBridge7] using N3.eq hInteger60 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS07.d.hi + (((((7 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS07.s1) * (q11BTab.getD 7 (pt 0)).hi))) = q11LiteralEndpointPi082FS08.d.hi := by simpa only [hBridge88, hBridge8] using N3.eq hInteger60 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge72]
  exact ⟨hBridge90, hBridge92, hBridge94, hBridge95, hBridge97, hBridge99, hBridge101, hBridge102⟩
def q11LiteralEndpointPi082FS09 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-353665928917 : Rat) / 1099511627776), ((-353665928907 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS09_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 9 = q11LiteralEndpointPi082FS09 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 8 q11LiteralEndpointPi082FS08 q11LiteralEndpointPi082FS09
    q11LiteralEndpointPi082FS08_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS09.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS09.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS09.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS09.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS09.v.lo = N3.frac (-353665928917) 1099511627776 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS09.v.hi = N3.frac (-353665928907) 1099511627776 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS09.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS09.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS08.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS08.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS08.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS08.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS08.v.lo = N3.frac (-175888561811) 549755813888 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS08.v.hi = N3.frac (-351777123613) 1099511627776 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS08.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS08.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((944402647 : Rat) / 549755813888) = N3.frac (944402647) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 8 (pt 0)).lo = ((944402647 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 8 (pt 0)).lo = N3.frac (944402647) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((1888805295 : Rat) / 1099511627776) = N3.frac (1888805295) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 8 (pt 0)).hi = ((1888805295 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 8 (pt 0)).hi = N3.frac (1888805295) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS08.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS08.c1) - q11LiteralEndpointPi082FS08.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS08.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS08.s1) - q11LiteralEndpointPi082FS08.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (8 : Nat) + 1 = 9 := by decide +kernel
  have hBridge41 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (9 : Int)
  have hBridge42 : (((8 : Nat) : Rat) + 1) = (9 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((8 : Nat) : Rat) + 1) = N3.frac (9) 1 := hBridge42.trans hBridge41
  have hInteger44 : (9 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS08.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (1888805295 : Int) * 1099511627776 = (-1888805295 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi) = N3.frac (-1888805295) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-175888561811 : Int) * 1099511627776 + (-1888805295 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-194429900596220889399296 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS08.v.lo + (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi)) = N3.frac (-194429900596220889399296) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-353665928917 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-194429900596220889399296 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-194429900596220889399296 : Int) * 1099511627776 < ((-353665928917 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS08.v.lo + (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi))) = N3.frac (-353665928917) 1099511627776 := FourierCross.rdnCert (-353665928917 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (944402647 : Int) * 549755813888 = (-944402647 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo) = N3.frac (-944402647) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : ((-351777123613 : Int) * 549755813888 + (-944402647 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-194429900590723331260416 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpointPi082FS08.v.hi + (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo)) = N3.frac (-194429900590723331260416) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger52 hInteger53 hInteger62)
  have hInteger64 : ((-353665928907 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-194429900590723331260416 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger65 : (-194429900590723331260416 : Int) * 1099511627776 ≤ (-353665928907 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge66 : (rup (q11LiteralEndpointPi082FS08.v.hi + (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo))) = N3.frac (-353665928907) 1099511627776 := FourierCross.rupCert (-353665928907 : Int) hInteger56 hBridge63 hInteger64 hInteger65
  have hInteger67 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge68 : (0 : Rat) ≤ ((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger67
  have hInteger69 : (0 : Int) * (944402647 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge70 : (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger69)
  have hInteger71 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (q11LiteralEndpointPi082FS08.d.lo + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge70).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger74 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge76 : (rdn (q11LiteralEndpointPi082FS08.d.lo + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger73 hBridge72 hInteger74 hInteger75
  have hInteger77 : (0 : Int) * (1888805295 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge78 : (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger77)
  have hInteger79 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (q11LiteralEndpointPi082FS08.d.hi + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge78).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger82 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger83 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge84 : (rup (q11LiteralEndpointPi082FS08.d.hi + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger81 hBridge80 hInteger82 hInteger83
  have hInteger85 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge86 : q11LiteralEndpointPi082FS08.c1 = q11LiteralEndpointPi082FS09.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS08.c1) - q11LiteralEndpointPi082FS08.c0) = q11LiteralEndpointPi082FS09.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS08.s1 = q11LiteralEndpointPi082FS09.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS08.s1) - q11LiteralEndpointPi082FS08.s0) = q11LiteralEndpointPi082FS09.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (-353665928917 : Int) * 1099511627776 = (-353665928917 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpointPi082FS08.v.lo + (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).hi))) = q11LiteralEndpointPi082FS09.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger92
  have hInteger94 : (-353665928907 : Int) * 1099511627776 = (-353665928907 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS08.v.hi + (q11LiteralEndpointPi082FS08.c1 * (q11BTab.getD 8 (pt 0)).lo))) = q11LiteralEndpointPi082FS09.v.hi := by simpa only [hBridge66, hBridge6] using N3.eq hInteger49 hInteger49 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS08.d.lo + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).lo))) = q11LiteralEndpointPi082FS09.d.lo := by simpa only [hBridge76, hBridge7] using N3.eq hInteger49 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS08.d.hi + (((((8 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS08.s1) * (q11BTab.getD 8 (pt 0)).hi))) = q11LiteralEndpointPi082FS09.d.hi := by simpa only [hBridge84, hBridge8] using N3.eq hInteger49 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge68]
  exact ⟨hBridge86, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpointPi082FS10 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-350822474547 : Rat) / 1099511627776), ((-43852809317 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS10_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 10 = q11LiteralEndpointPi082FS10 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 9 q11LiteralEndpointPi082FS09 q11LiteralEndpointPi082FS10
    q11LiteralEndpointPi082FS09_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS10.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS10.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS10.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS10.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS10.v.lo = N3.frac (-350822474547) 1099511627776 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS10.v.hi = N3.frac (-43852809317) 137438953472 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS10.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS10.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS09.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS09.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS09.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS09.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS09.v.lo = N3.frac (-353665928917) 1099511627776 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS09.v.hi = N3.frac (-353665928907) 1099511627776 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS09.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS09.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS09, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((1421727185 : Rat) / 549755813888) = N3.frac (1421727185) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 9 (pt 0)).lo = ((1421727185 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 9 (pt 0)).lo = N3.frac (1421727185) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((2843454371 : Rat) / 1099511627776) = N3.frac (2843454371) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 9 (pt 0)).hi = ((2843454371 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 9 (pt 0)).hi = N3.frac (2843454371) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS09.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS09.c1) - q11LiteralEndpointPi082FS09.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS09.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS09.s1) - q11LiteralEndpointPi082FS09.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (9 : Nat) + 1 = 10 := by decide +kernel
  have hBridge41 : (10 : Rat) = N3.frac (10) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (10 : Int)
  have hBridge42 : (((9 : Nat) : Rat) + 1) = (10 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((9 : Nat) : Rat) + 1) = N3.frac (10) 1 := hBridge42.trans hBridge41
  have hInteger44 : (10 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS09.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (1421727185 : Int) * 549755813888 = (1421727185 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo) = N3.frac (1421727185) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-353665928917 : Int) * 549755813888 + (1421727185 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-192866695024788149108736 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS09.v.lo + (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo)) = N3.frac (-192866695024788149108736) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-350822474547 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-192866695024788149108736 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-192866695024788149108736 : Int) * 1099511627776 < ((-350822474547 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS09.v.lo + (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo))) = N3.frac (-350822474547) 1099511627776 := FourierCross.rdnCert (-350822474547 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (2843454371 : Int) * 1099511627776 = (2843454371 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi) = N3.frac (2843454371) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-353665928907 : Int) * 1099511627776 + (2843454371 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-385733390037481670311936 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS09.v.hi + (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi)) = N3.frac (-385733390037481670311936) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-350822474536 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-385733390037481670311936 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-385733390037481670311936 : Int) * 1099511627776 ≤ (-350822474536 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS09.v.hi + (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi))) = N3.frac (-350822474536) 1099511627776 := FourierCross.rupCert (-350822474536 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (1421727185 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS09.d.lo + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS09.d.lo + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (2843454371 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS09.d.hi + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS09.d.hi + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS09.c1 = q11LiteralEndpointPi082FS10.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS09.c1) - q11LiteralEndpointPi082FS09.c0) = q11LiteralEndpointPi082FS10.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS09.s1 = q11LiteralEndpointPi082FS10.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS09.s1) - q11LiteralEndpointPi082FS09.s0) = q11LiteralEndpointPi082FS10.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-350822474547 : Int) * 1099511627776 = (-350822474547 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS09.v.lo + (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).lo))) = q11LiteralEndpointPi082FS10.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-350822474536 : Int) * 137438953472 = (-43852809317 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS09.v.hi + (q11LiteralEndpointPi082FS09.c1 * (q11BTab.getD 9 (pt 0)).hi))) = q11LiteralEndpointPi082FS10.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS09.d.lo + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).lo))) = q11LiteralEndpointPi082FS10.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS09.d.hi + (((((9 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS09.s1) * (q11BTab.getD 9 (pt 0)).hi))) = q11LiteralEndpointPi082FS10.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS11 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352742056171 : Rat) / 1099511627776), ((-352742056159 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS11_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 11 = q11LiteralEndpointPi082FS11 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 10 q11LiteralEndpointPi082FS10 q11LiteralEndpointPi082FS11
    q11LiteralEndpointPi082FS10_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS11.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS11.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS11.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS11.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS11.v.lo = N3.frac (-352742056171) 1099511627776 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS11.v.hi = N3.frac (-352742056159) 1099511627776 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS11.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS11.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS10.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS10.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS10.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS10.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS10.v.lo = N3.frac (-350822474547) 1099511627776 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS10.v.hi = N3.frac (-43852809317) 137438953472 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS10.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS10.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS10, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((1919581623 : Rat) / 1099511627776) = N3.frac (1919581623) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 10 (pt 0)).lo = ((1919581623 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 10 (pt 0)).lo = N3.frac (1919581623) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((239947703 : Rat) / 137438953472) = N3.frac (239947703) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 10 (pt 0)).hi = ((239947703 : Rat) / 137438953472) := by rfl
  have hBridge27 : (q11BTab.getD 10 (pt 0)).hi = N3.frac (239947703) 137438953472 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS10.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS10.c1) - q11LiteralEndpointPi082FS10.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS10.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS10.s1) - q11LiteralEndpointPi082FS10.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (10 : Nat) + 1 = 11 := by decide +kernel
  have hBridge41 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (11 : Int)
  have hBridge42 : (((10 : Nat) : Rat) + 1) = (11 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((10 : Nat) : Rat) + 1) = N3.frac (11) 1 := hBridge42.trans hBridge41
  have hInteger44 : (11 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS10.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (239947703 : Int) * 137438953472 = (-239947703 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi) = N3.frac (-239947703) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-350822474547 : Int) * 137438953472 + (-239947703 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (-48480499045703679475712 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS10.v.lo + (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi)) = N3.frac (-48480499045703679475712) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352742056171 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48480499045703679475712 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48480499045703679475712 : Int) * 1099511627776 < ((-352742056171 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS10.v.lo + (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi))) = N3.frac (-352742056171) 1099511627776 := FourierCross.rdnCert (-352742056171 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (1919581623 : Int) * 1099511627776 = (-1919581623 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo) = N3.frac (-1919581623) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : ((-43852809317 : Int) * 1099511627776 + (-1919581623 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (-48480499044054412034048 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpointPi082FS10.v.hi + (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo)) = N3.frac (-48480499044054412034048) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger52 hInteger53 hInteger62)
  have hInteger64 : ((-352742056159 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (-48480499044054412034048 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger65 : (-48480499044054412034048 : Int) * 1099511627776 ≤ (-352742056159 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge66 : (rup (q11LiteralEndpointPi082FS10.v.hi + (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo))) = N3.frac (-352742056159) 1099511627776 := FourierCross.rupCert (-352742056159 : Int) hInteger56 hBridge63 hInteger64 hInteger65
  have hInteger67 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge68 : (0 : Rat) ≤ ((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger67
  have hInteger69 : (0 : Int) * (1919581623 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge70 : (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger69)
  have hInteger71 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11LiteralEndpointPi082FS10.d.lo + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge70).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge76 : (rdn (q11LiteralEndpointPi082FS10.d.lo + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger73 hBridge72 hInteger74 hInteger75
  have hInteger77 : (0 : Int) * (239947703 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge78 : (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger77)
  have hInteger79 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge80 : (q11LiteralEndpointPi082FS10.d.hi + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge78).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger82 : ((0 : Int) - 1) * 137438953472 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger83 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 137438953472 := by decide +kernel
  have hBridge84 : (rup (q11LiteralEndpointPi082FS10.d.hi + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger81 hBridge80 hInteger82 hInteger83
  have hInteger85 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge86 : q11LiteralEndpointPi082FS10.c1 = q11LiteralEndpointPi082FS11.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS10.c1) - q11LiteralEndpointPi082FS10.c0) = q11LiteralEndpointPi082FS11.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS10.s1 = q11LiteralEndpointPi082FS11.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS10.s1) - q11LiteralEndpointPi082FS10.s0) = q11LiteralEndpointPi082FS11.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (-352742056171 : Int) * 1099511627776 = (-352742056171 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpointPi082FS10.v.lo + (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).hi))) = q11LiteralEndpointPi082FS11.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger92
  have hInteger94 : (-352742056159 : Int) * 1099511627776 = (-352742056159 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS10.v.hi + (q11LiteralEndpointPi082FS10.c1 * (q11BTab.getD 10 (pt 0)).lo))) = q11LiteralEndpointPi082FS11.v.hi := by simpa only [hBridge66, hBridge6] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS10.d.lo + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).lo))) = q11LiteralEndpointPi082FS11.d.lo := by simpa only [hBridge76, hBridge7] using N3.eq hInteger52 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS10.d.hi + (((((10 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS10.s1) * (q11BTab.getD 10 (pt 0)).hi))) = q11LiteralEndpointPi082FS11.d.hi := by simpa only [hBridge84, hBridge8] using N3.eq hInteger52 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge68]
  exact ⟨hBridge86, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpointPi082FS12 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176230369353 : Rat) / 549755813888), ((-352460738693 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS12_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 12 = q11LiteralEndpointPi082FS12 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 11 q11LiteralEndpointPi082FS11 q11LiteralEndpointPi082FS12
    q11LiteralEndpointPi082FS11_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS12.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS12.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS12.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS12.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS12.v.lo = N3.frac (-176230369353) 549755813888 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS12.v.hi = N3.frac (-352460738693) 1099511627776 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS12.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS12.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS11.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS11.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS11.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS11.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS11.v.lo = N3.frac (-352742056171) 1099511627776 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS11.v.hi = N3.frac (-352742056159) 1099511627776 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS11.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS11.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((281317465 : Rat) / 1099511627776) = N3.frac (281317465) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 11 (pt 0)).lo = ((281317465 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 11 (pt 0)).lo = N3.frac (281317465) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((140658733 : Rat) / 549755813888) = N3.frac (140658733) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 11 (pt 0)).hi = ((140658733 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 11 (pt 0)).hi = N3.frac (140658733) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS11.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS11.c1) - q11LiteralEndpointPi082FS11.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS11.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS11.s1) - q11LiteralEndpointPi082FS11.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (11 : Nat) + 1 = 12 := by decide +kernel
  have hBridge41 : (12 : Rat) = N3.frac (12) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (12 : Int)
  have hBridge42 : (((11 : Nat) : Rat) + 1) = (12 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((11 : Nat) : Rat) + 1) = N3.frac (12) 1 := hBridge42.trans hBridge41
  have hInteger44 : (12 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS11.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (281317465 : Int) * 1099511627776 = (281317465 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo) = N3.frac (281317465) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352742056171 : Int) * 1099511627776 + (281317465 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387534680541765467897856 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS11.v.lo + (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo)) = N3.frac (-387534680541765467897856) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352460738706 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387534680541765467897856 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387534680541765467897856 : Int) * 1099511627776 < ((-352460738706 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS11.v.lo + (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo))) = N3.frac (-352460738706) 1099511627776 := FourierCross.rdnCert (-352460738706 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (140658733 : Int) * 549755813888 = (140658733 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi) = N3.frac (140658733) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352742056159 : Int) * 549755813888 + (140658733 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193767340263735908368384 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS11.v.hi + (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi)) = N3.frac (-193767340263735908368384) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352460738693 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193767340263735908368384 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (-193767340263735908368384 : Int) * 1099511627776 ≤ (-352460738693 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS11.v.hi + (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi))) = N3.frac (-352460738693) 1099511627776 := FourierCross.rupCert (-352460738693 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (281317465 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS11.d.lo + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS11.d.lo + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (140658733 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS11.d.hi + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS11.d.hi + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS11.c1 = q11LiteralEndpointPi082FS12.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS11.c1) - q11LiteralEndpointPi082FS11.c0) = q11LiteralEndpointPi082FS12.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS11.s1 = q11LiteralEndpointPi082FS12.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS11.s1) - q11LiteralEndpointPi082FS11.s0) = q11LiteralEndpointPi082FS12.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352460738706 : Int) * 549755813888 = (-176230369353 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS11.v.lo + (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).lo))) = q11LiteralEndpointPi082FS12.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger59 hInteger94
  have hInteger96 : (-352460738693 : Int) * 1099511627776 = (-352460738693 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS11.v.hi + (q11LiteralEndpointPi082FS11.c1 * (q11BTab.getD 11 (pt 0)).hi))) = q11LiteralEndpointPi082FS12.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS11.d.lo + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).lo))) = q11LiteralEndpointPi082FS12.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS11.d.hi + (((((11 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS11.s1) * (q11BTab.getD 11 (pt 0)).hi))) = q11LiteralEndpointPi082FS12.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpointPi082FS13 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-351479033109 : Rat) / 1099511627776), ((-351479033095 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS13_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 13 = q11LiteralEndpointPi082FS13 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 12 q11LiteralEndpointPi082FS12 q11LiteralEndpointPi082FS13
    q11LiteralEndpointPi082FS12_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS13.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS13.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS13.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS13.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS13.v.lo = N3.frac (-351479033109) 1099511627776 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS13.v.hi = N3.frac (-351479033095) 1099511627776 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS13.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS13.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS12.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS12.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS12.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS12.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS12.v.lo = N3.frac (-176230369353) 549755813888 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS12.v.hi = N3.frac (-352460738693) 1099511627776 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS12.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS12.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS12, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-490852799 : Rat) / 549755813888) = N3.frac (-490852799) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 12 (pt 0)).lo = ((-490852799 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 12 (pt 0)).lo = N3.frac (-490852799) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-981705597 : Rat) / 1099511627776) = N3.frac (-981705597) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 12 (pt 0)).hi = ((-981705597 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 12 (pt 0)).hi = N3.frac (-981705597) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS12.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS12.c1) - q11LiteralEndpointPi082FS12.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS12.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS12.s1) - q11LiteralEndpointPi082FS12.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (12 : Nat) + 1 = 13 := by decide +kernel
  have hBridge41 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (13 : Int)
  have hBridge42 : (((12 : Nat) : Rat) + 1) = (13 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((12 : Nat) : Rat) + 1) = N3.frac (13) 1 := hBridge42.trans hBridge41
  have hInteger44 : (13 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS12.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-981705597 : Int) * 1099511627776 = (981705597 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi) = N3.frac (981705597) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-176230369353 : Int) * 1099511627776 + (981705597 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193227641911405594017792 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS12.v.lo + (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi)) = N3.frac (-193227641911405594017792) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351479033109 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193227641911405594017792 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193227641911405594017792 : Int) * 1099511627776 < ((-351479033109 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS12.v.lo + (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi))) = N3.frac (-351479033109) 1099511627776 := FourierCross.rdnCert (-351479033109 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (-490852799 : Int) * 549755813888 = (490852799 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo) = N3.frac (490852799) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : ((-352460738693 : Int) * 549755813888 + (490852799 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193227641903709012623360 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpointPi082FS12.v.hi + (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo)) = N3.frac (-193227641903709012623360) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger52 hInteger53 hInteger62)
  have hInteger64 : ((-351479033095 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193227641903709012623360 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger65 : (-193227641903709012623360 : Int) * 1099511627776 ≤ (-351479033095 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge66 : (rup (q11LiteralEndpointPi082FS12.v.hi + (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo))) = N3.frac (-351479033095) 1099511627776 := FourierCross.rupCert (-351479033095 : Int) hInteger56 hBridge63 hInteger64 hInteger65
  have hInteger67 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge68 : (0 : Rat) ≤ ((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger67
  have hInteger69 : (0 : Int) * (-490852799 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge70 : (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger69)
  have hInteger71 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (q11LiteralEndpointPi082FS12.d.lo + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge70).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger74 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge76 : (rdn (q11LiteralEndpointPi082FS12.d.lo + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger73 hBridge72 hInteger74 hInteger75
  have hInteger77 : (0 : Int) * (-981705597 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge78 : (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger77)
  have hInteger79 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (q11LiteralEndpointPi082FS12.d.hi + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge78).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger82 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger83 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge84 : (rup (q11LiteralEndpointPi082FS12.d.hi + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger81 hBridge80 hInteger82 hInteger83
  have hInteger85 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge86 : q11LiteralEndpointPi082FS12.c1 = q11LiteralEndpointPi082FS13.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS12.c1) - q11LiteralEndpointPi082FS12.c0) = q11LiteralEndpointPi082FS13.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS12.s1 = q11LiteralEndpointPi082FS13.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS12.s1) - q11LiteralEndpointPi082FS12.s0) = q11LiteralEndpointPi082FS13.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (-351479033109 : Int) * 1099511627776 = (-351479033109 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpointPi082FS12.v.lo + (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).hi))) = q11LiteralEndpointPi082FS13.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger92
  have hInteger94 : (-351479033095 : Int) * 1099511627776 = (-351479033095 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS12.v.hi + (q11LiteralEndpointPi082FS12.c1 * (q11BTab.getD 12 (pt 0)).lo))) = q11LiteralEndpointPi082FS13.v.hi := by simpa only [hBridge66, hBridge6] using N3.eq hInteger49 hInteger49 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS12.d.lo + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).lo))) = q11LiteralEndpointPi082FS13.d.lo := by simpa only [hBridge76, hBridge7] using N3.eq hInteger49 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS12.d.hi + (((((12 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS12.s1) * (q11BTab.getD 12 (pt 0)).hi))) = q11LiteralEndpointPi082FS13.d.hi := by simpa only [hBridge84, hBridge8] using N3.eq hInteger49 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge68]
  exact ⟨hBridge86, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpointPi082FS14 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352805417459 : Rat) / 1099511627776), ((-88201354361 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS14_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 14 = q11LiteralEndpointPi082FS14 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 13 q11LiteralEndpointPi082FS13 q11LiteralEndpointPi082FS14
    q11LiteralEndpointPi082FS13_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS14.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS14.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS14.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS14.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS14.v.lo = N3.frac (-352805417459) 1099511627776 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS14.v.hi = N3.frac (-88201354361) 274877906944 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS14.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS14.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS13.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS13.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS13.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS13.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS13.v.lo = N3.frac (-351479033109) 1099511627776 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS13.v.hi = N3.frac (-351479033095) 1099511627776 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS13.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS13.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS13, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-663192175 : Rat) / 549755813888) = N3.frac (-663192175) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 13 (pt 0)).lo = ((-663192175 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 13 (pt 0)).lo = N3.frac (-663192175) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-1326384349 : Rat) / 1099511627776) = N3.frac (-1326384349) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 13 (pt 0)).hi = ((-1326384349 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 13 (pt 0)).hi = N3.frac (-1326384349) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS13.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS13.c1) - q11LiteralEndpointPi082FS13.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS13.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS13.s1) - q11LiteralEndpointPi082FS13.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (13 : Nat) + 1 = 14 := by decide +kernel
  have hBridge41 : (14 : Rat) = N3.frac (14) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (14 : Int)
  have hBridge42 : (((13 : Nat) : Rat) + 1) = (14 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((13 : Nat) : Rat) + 1) = N3.frac (14) 1 := hBridge42.trans hBridge41
  have hInteger44 : (14 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS13.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-663192175 : Int) * 549755813888 = (-663192175 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo) = N3.frac (-663192175) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-351479033109 : Int) * 549755813888 + (-663192175 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193956829419268149870592 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS13.v.lo + (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo)) = N3.frac (-193956829419268149870592) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352805417459 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193956829419268149870592 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193956829419268149870592 : Int) * 1099511627776 < ((-352805417459 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS13.v.lo + (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo))) = N3.frac (-352805417459) 1099511627776 := FourierCross.rdnCert (-352805417459 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (-1326384349 : Int) * 1099511627776 = (-1326384349 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi) = N3.frac (-1326384349) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-351479033095 : Int) * 1099511627776 + (-1326384349 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387913658822043625324544 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS13.v.hi + (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi)) = N3.frac (-387913658822043625324544) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352805417444 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387913658822043625324544 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387913658822043625324544 : Int) * 1099511627776 ≤ (-352805417444 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS13.v.hi + (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi))) = N3.frac (-352805417444) 1099511627776 := FourierCross.rupCert (-352805417444 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-663192175 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS13.d.lo + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS13.d.lo + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-1326384349 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS13.d.hi + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS13.d.hi + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS13.c1 = q11LiteralEndpointPi082FS14.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS13.c1) - q11LiteralEndpointPi082FS13.c0) = q11LiteralEndpointPi082FS14.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS13.s1 = q11LiteralEndpointPi082FS14.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS13.s1) - q11LiteralEndpointPi082FS13.s0) = q11LiteralEndpointPi082FS14.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352805417459 : Int) * 1099511627776 = (-352805417459 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS13.v.lo + (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).lo))) = q11LiteralEndpointPi082FS14.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-352805417444 : Int) * 274877906944 = (-88201354361 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS13.v.hi + (q11LiteralEndpointPi082FS13.c1 * (q11BTab.getD 13 (pt 0)).hi))) = q11LiteralEndpointPi082FS14.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS13.d.lo + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).lo))) = q11LiteralEndpointPi082FS14.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS13.d.hi + (((((13 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS13.s1) * (q11BTab.getD 13 (pt 0)).hi))) = q11LiteralEndpointPi082FS14.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS15 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-351967092103 : Rat) / 1099511627776), ((-351967092087 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS15_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 15 = q11LiteralEndpointPi082FS15 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 14 q11LiteralEndpointPi082FS14 q11LiteralEndpointPi082FS15
    q11LiteralEndpointPi082FS14_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS15.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS15.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS15.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS15.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS15.v.lo = N3.frac (-351967092103) 1099511627776 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS15.v.hi = N3.frac (-351967092087) 1099511627776 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS15.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS15.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS14.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS14.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS14.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS14.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS14.v.lo = N3.frac (-352805417459) 1099511627776 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS14.v.hi = N3.frac (-88201354361) 274877906944 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS14.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS14.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS14, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-838325357 : Rat) / 1099511627776) = N3.frac (-838325357) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 14 (pt 0)).lo = ((-838325357 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 14 (pt 0)).lo = N3.frac (-838325357) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-209581339 : Rat) / 274877906944) = N3.frac (-209581339) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 14 (pt 0)).hi = ((-209581339 : Rat) / 274877906944) := by rfl
  have hBridge27 : (q11BTab.getD 14 (pt 0)).hi = N3.frac (-209581339) 274877906944 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS14.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS14.c1) - q11LiteralEndpointPi082FS14.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS14.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS14.s1) - q11LiteralEndpointPi082FS14.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (14 : Nat) + 1 = 15 := by decide +kernel
  have hBridge41 : (15 : Rat) = N3.frac (15) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (15 : Int)
  have hBridge42 : (((14 : Nat) : Rat) + 1) = (15 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((14 : Nat) : Rat) + 1) = N3.frac (15) 1 := hBridge42.trans hBridge41
  have hInteger44 : (15 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS14.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-209581339 : Int) * 274877906944 = (209581339 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi) = N3.frac (209581339) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352805417459 : Int) * 274877906944 + (209581339 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (-96747977590438711263232 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS14.v.lo + (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi)) = N3.frac (-96747977590438711263232) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351967092103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (-96747977590438711263232 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-96747977590438711263232 : Int) * 1099511627776 < ((-351967092103 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS14.v.lo + (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi))) = N3.frac (-351967092103) 1099511627776 := FourierCross.rdnCert (-351967092103 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (-838325357 : Int) * 1099511627776 = (838325357 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo) = N3.frac (838325357) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : ((-88201354361 : Int) * 1099511627776 + (838325357 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (-96747977586040664752128 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpointPi082FS14.v.hi + (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo)) = N3.frac (-96747977586040664752128) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger52 hInteger53 hInteger62)
  have hInteger64 : ((-351967092087 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96747977586040664752128 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger65 : (-96747977586040664752128 : Int) * 1099511627776 ≤ (-351967092087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge66 : (rup (q11LiteralEndpointPi082FS14.v.hi + (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo))) = N3.frac (-351967092087) 1099511627776 := FourierCross.rupCert (-351967092087 : Int) hInteger56 hBridge63 hInteger64 hInteger65
  have hInteger67 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge68 : (0 : Rat) ≤ ((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger67
  have hInteger69 : (0 : Int) * (-838325357 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge70 : (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger69)
  have hInteger71 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11LiteralEndpointPi082FS14.d.lo + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge70).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge76 : (rdn (q11LiteralEndpointPi082FS14.d.lo + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger73 hBridge72 hInteger74 hInteger75
  have hInteger77 : (0 : Int) * (-209581339 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge78 : (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger77)
  have hInteger79 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge80 : (q11LiteralEndpointPi082FS14.d.hi + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge78).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger82 : ((0 : Int) - 1) * 274877906944 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger83 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 274877906944 := by decide +kernel
  have hBridge84 : (rup (q11LiteralEndpointPi082FS14.d.hi + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger81 hBridge80 hInteger82 hInteger83
  have hInteger85 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge86 : q11LiteralEndpointPi082FS14.c1 = q11LiteralEndpointPi082FS15.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS14.c1) - q11LiteralEndpointPi082FS14.c0) = q11LiteralEndpointPi082FS15.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS14.s1 = q11LiteralEndpointPi082FS15.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS14.s1) - q11LiteralEndpointPi082FS14.s0) = q11LiteralEndpointPi082FS15.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (-351967092103 : Int) * 1099511627776 = (-351967092103 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpointPi082FS14.v.lo + (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).hi))) = q11LiteralEndpointPi082FS15.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger92
  have hInteger94 : (-351967092087 : Int) * 1099511627776 = (-351967092087 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS14.v.hi + (q11LiteralEndpointPi082FS14.c1 * (q11BTab.getD 14 (pt 0)).lo))) = q11LiteralEndpointPi082FS15.v.hi := by simpa only [hBridge66, hBridge6] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS14.d.lo + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).lo))) = q11LiteralEndpointPi082FS15.d.lo := by simpa only [hBridge76, hBridge7] using N3.eq hInteger52 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS14.d.hi + (((((14 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS14.s1) * (q11BTab.getD 14 (pt 0)).hi))) = q11LiteralEndpointPi082FS15.d.hi := by simpa only [hBridge84, hBridge8] using N3.eq hInteger52 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge68]
  exact ⟨hBridge86, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩

end Li2Lean.P0.Q11Data
end
