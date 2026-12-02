/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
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
def q11LiteralEndpointPi082FS00 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 0 = q11LiteralEndpointPi082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) q11LiteralEndpointPi082FS00 ?_
  have hBridge1 : q11LiteralEndpointPi082FS00.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS00.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS00.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS00.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS00.v.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS00.v.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS00.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS00.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hInteger14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger15 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge16 : (1 : Rat) = q11LiteralEndpointPi082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInteger14 hInteger14 hInteger15
  have hInteger17 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge18 : (-1 : Rat) = q11LiteralEndpointPi082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInteger14 hInteger14 hInteger17
  have hInteger19 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge20 : (0 : Rat) = q11LiteralEndpointPi082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInteger14 hInteger14 hInteger19
  have hBridge21 : (0 : Rat) = q11LiteralEndpointPi082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInteger14 hInteger14 hInteger19
  have hBridge22 : (0 : Rat) = q11LiteralEndpointPi082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInteger14 hInteger14 hInteger19
  have hBridge23 : (0 : Rat) = q11LiteralEndpointPi082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInteger14 hInteger14 hInteger19
  have hBridge24 : (0 : Rat) = q11LiteralEndpointPi082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInteger14 hInteger14 hInteger19
  have hBridge25 : (0 : Rat) = q11LiteralEndpointPi082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInteger14 hInteger14 hInteger19
  simp only [q11FSFields081, pt]
  exact ⟨hBridge16, hBridge18, hBridge20, hBridge21, hBridge22, hBridge23, hBridge24, hBridge25⟩
def q11LiteralEndpointPi082FS01 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-470844197229 : Rat) / 1099511627776), ((-470844197227 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 1 = q11LiteralEndpointPi082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 0 q11LiteralEndpointPi082FS00 q11LiteralEndpointPi082FS01
    q11LiteralEndpointPi082FS00_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS01.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS01.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS01.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS01.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS01.v.lo = N3.frac (-470844197229) 1099511627776 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS01.v.hi = N3.frac (-470844197227) 1099511627776 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS01.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS01.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS00.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS00.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS00.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS00.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS00.v.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS00.v.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS00.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS00.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS00.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS00.c1) - q11LiteralEndpointPi082FS00.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS00.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS00.s1) - q11LiteralEndpointPi082FS00.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge41 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge42 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((0 : Nat) : Rat) + 1) = N3.frac (1) 1 := hBridge42.trans hBridge41
  have hInteger44 : (1 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS00.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (470844197229 : Int) * 1099511627776 = (-470844197229 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-470844197229) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : ((0 : Int) * 1099511627776 + (-470844197229 : Int) * 1) * 1099511627776 = (-470844197229 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge53 : (q11LiteralEndpointPi082FS00.v.lo + (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-470844197229) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger52)
  have hInteger54 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger55 : (-470844197229 : Int) * 1099511627776 ≤ (-470844197229 : Int) * 1099511627776 := by decide +kernel
  have hInteger56 : (-470844197229 : Int) * 1099511627776 < ((-470844197229 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge57 : (rdn (q11LiteralEndpointPi082FS00.v.lo + (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-470844197229) 1099511627776 := FourierCross.rdnCert (-470844197229 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (-1 : Int) * (470844197227 : Int) * 1099511627776 = (-470844197227 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge59 : (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-470844197227) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger58)
  have hInteger60 : ((0 : Int) * 1099511627776 + (-470844197227 : Int) * 1) * 1099511627776 = (-470844197227 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS00.v.hi + (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-470844197227) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge59).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger60)
  have hInteger62 : ((-470844197227 : Int) - 1) * 1099511627776 < (-470844197227 : Int) * 1099511627776 := by decide +kernel
  have hInteger63 : (-470844197227 : Int) * 1099511627776 ≤ (-470844197227 : Int) * 1099511627776 := by decide +kernel
  have hBridge64 : (rup (q11LiteralEndpointPi082FS00.v.hi + (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-470844197227) 1099511627776 := FourierCross.rupCert (-470844197227 : Int) hInteger54 hBridge61 hInteger62 hInteger63
  have hInteger65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger65
  have hInteger67 : (0 : Int) * (470844197227 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge68 : (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger67)
  have hInteger69 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11LiteralEndpointPi082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge68).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger69)
  have hInteger71 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger72 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge73 : (rdn (q11LiteralEndpointPi082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger54 hBridge70 hInteger71 hInteger72
  have hInteger74 : (0 : Int) * (470844197229 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger74)
  have hBridge76 : (q11LiteralEndpointPi082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge75).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger69)
  have hInteger77 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge78 : (rup (q11LiteralEndpointPi082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger54 hBridge76 hInteger77 hInteger71
  have hInteger79 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge80 : q11LiteralEndpointPi082FS00.c1 = q11LiteralEndpointPi082FS01.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger79
  have hInteger81 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge82 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS00.c1) - q11LiteralEndpointPi082FS00.c0) = q11LiteralEndpointPi082FS01.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger81
  have hInteger83 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge84 : q11LiteralEndpointPi082FS00.s1 = q11LiteralEndpointPi082FS01.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger83
  have hBridge85 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS00.s1) - q11LiteralEndpointPi082FS00.s0) = q11LiteralEndpointPi082FS01.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger83
  have hInteger86 : (-470844197229 : Int) * 1099511627776 = (-470844197229 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rdn (q11LiteralEndpointPi082FS00.v.lo + (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralEndpointPi082FS01.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger49 hInteger49 hInteger86
  have hInteger88 : (-470844197227 : Int) * 1099511627776 = (-470844197227 : Int) * 1099511627776 := by decide +kernel
  have hBridge89 : (rup (q11LiteralEndpointPi082FS00.v.hi + (q11LiteralEndpointPi082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralEndpointPi082FS01.v.hi := by simpa only [hBridge64, hBridge6] using N3.eq hInteger49 hInteger49 hInteger88
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpointPi082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralEndpointPi082FS01.d.lo := by simpa only [hBridge73, hBridge7] using N3.eq hInteger49 hInteger28 hInteger90
  have hBridge92 : (rup (q11LiteralEndpointPi082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralEndpointPi082FS01.d.hi := by simpa only [hBridge78, hBridge8] using N3.eq hInteger49 hInteger28 hInteger90
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge66]
  exact ⟨hBridge80, hBridge82, hBridge84, hBridge85, hBridge87, hBridge89, hBridge91, hBridge92⟩
def q11LiteralEndpointPi082FS02 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-303520659685 : Rat) / 1099511627776), ((-151760329841 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 2 = q11LiteralEndpointPi082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 1 q11LiteralEndpointPi082FS01 q11LiteralEndpointPi082FS02
    q11LiteralEndpointPi082FS01_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS02.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS02.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS02.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS02.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS02.v.lo = N3.frac (-303520659685) 1099511627776 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS02.v.hi = N3.frac (-151760329841) 549755813888 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS02.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS02.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS01.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS01.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS01.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS01.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS01.v.lo = N3.frac (-470844197229) 1099511627776 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS01.v.hi = N3.frac (-470844197227) 1099511627776 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS01.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS01.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS01.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS01.c1) - q11LiteralEndpointPi082FS01.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS01.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS01.s1) - q11LiteralEndpointPi082FS01.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge41 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge42 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((1 : Nat) : Rat) + 1) = N3.frac (2) 1 := hBridge42.trans hBridge41
  have hInteger44 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS01.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (20915442193 : Int) * 137438953472 = (20915442193 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (20915442193) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-470844197229 : Int) * 137438953472 + (20915442193 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (-41715561824237461176320 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS01.v.lo + (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-41715561824237461176320) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-303520659685 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-41715561824237461176320 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-41715561824237461176320 : Int) * 1099511627776 < ((-303520659685 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS01.v.lo + (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-303520659685) 1099511627776 := FourierCross.rdnCert (-303520659685 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (167323537545 : Int) * 1099511627776 = (167323537545 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (167323537545) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-470844197227 : Int) * 1099511627776 + (167323537545 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-333724494590601154527232 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS01.v.hi + (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-333724494590601154527232) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-303520659682 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-333724494590601154527232 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-333724494590601154527232 : Int) * 1099511627776 ≤ (-303520659682 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS01.v.hi + (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-303520659682) 1099511627776 := FourierCross.rupCert (-303520659682 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (20915442193 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge72 : (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (167323537545 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS01.c1 = q11LiteralEndpointPi082FS02.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS01.c1) - q11LiteralEndpointPi082FS01.c0) = q11LiteralEndpointPi082FS02.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS01.s1 = q11LiteralEndpointPi082FS02.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS01.s1) - q11LiteralEndpointPi082FS01.s0) = q11LiteralEndpointPi082FS02.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-303520659685 : Int) * 1099511627776 = (-303520659685 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS01.v.lo + (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralEndpointPi082FS02.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-303520659682 : Int) * 549755813888 = (-151760329841 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS01.v.hi + (q11LiteralEndpointPi082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralEndpointPi082FS02.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralEndpointPi082FS02.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralEndpointPi082FS02.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS03 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-184033427277 : Rat) / 549755813888), ((-184033427275 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 3 = q11LiteralEndpointPi082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 2 q11LiteralEndpointPi082FS02 q11LiteralEndpointPi082FS03
    q11LiteralEndpointPi082FS02_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS03.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS03.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS03.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS03.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS03.v.lo = N3.frac (-184033427277) 549755813888 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS03.v.hi = N3.frac (-184033427275) 549755813888 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS03.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS03.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS02.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS02.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS02.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS02.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS02.v.lo = N3.frac (-303520659685) 1099511627776 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS02.v.hi = N3.frac (-151760329841) 549755813888 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS02.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS02.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS02.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS02.c1) - q11LiteralEndpointPi082FS02.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS02.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS02.s1) - q11LiteralEndpointPi082FS02.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge41 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (3 : Int)
  have hBridge42 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((2 : Nat) : Rat) + 1) = N3.frac (3) 1 := hBridge42.trans hBridge41
  have hInteger44 : (3 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS02.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (64546194869 : Int) * 1099511627776 = (-64546194869 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (-64546194869) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-303520659685 : Int) * 1099511627776 + (-64546194869 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-404693786381060778491904 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS02.v.lo + (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-404693786381060778491904) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-368066854554 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-404693786381060778491904 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-404693786381060778491904 : Int) * 1099511627776 < ((-368066854554 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS02.v.lo + (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-368066854554) 1099511627776 := FourierCross.rdnCert (-368066854554 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (16136548717 : Int) * 274877906944 = (-16136548717 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (-16136548717) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-151760329841 : Int) * 274877906944 + (-16136548717 : Int) * 549755813888) * ((1 * 2 ^ 77 : Nat) : Int) = (-50586723297082841497600 : Int) * 549755813888 * 274877906944 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS02.v.hi + (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-50586723297082841497600) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger59 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-368066854550 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (-50586723297082841497600 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger68 : (-50586723297082841497600 : Int) * 1099511627776 ≤ (-368066854550 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS02.v.hi + (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-368066854550) 1099511627776 := FourierCross.rupCert (-368066854550 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (16136548717 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge73 : (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger72)
  have hInteger74 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger74)
  have hInteger76 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (64546194869 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS02.c1 = q11LiteralEndpointPi082FS03.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS02.c1) - q11LiteralEndpointPi082FS02.c0) = q11LiteralEndpointPi082FS03.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS02.s1 = q11LiteralEndpointPi082FS03.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS02.s1) - q11LiteralEndpointPi082FS02.s0) = q11LiteralEndpointPi082FS03.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-368066854554 : Int) * 549755813888 = (-184033427277 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS02.v.lo + (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralEndpointPi082FS03.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger62 hInteger95
  have hInteger97 : (-368066854550 : Int) * 549755813888 = (-184033427275 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS02.v.hi + (q11LiteralEndpointPi082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralEndpointPi082FS03.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger62 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralEndpointPi082FS03.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralEndpointPi082FS03.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS04 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-175757450319 : Rat) / 549755813888), ((-351514900633 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 4 = q11LiteralEndpointPi082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 3 q11LiteralEndpointPi082FS03 q11LiteralEndpointPi082FS04
    q11LiteralEndpointPi082FS03_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS04.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS04.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS04.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS04.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS04.v.lo = N3.frac (-175757450319) 549755813888 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS04.v.hi = N3.frac (-351514900633) 1099511627776 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS04.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS04.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS03.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS03.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS03.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS03.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS03.v.lo = N3.frac (-184033427277) 549755813888 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS03.v.hi = N3.frac (-184033427275) 549755813888 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS03.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS03.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS03.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS03.c1) - q11LiteralEndpointPi082FS03.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS03.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS03.s1) - q11LiteralEndpointPi082FS03.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge41 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (4 : Int)
  have hBridge42 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((3 : Nat) : Rat) + 1) = N3.frac (4) 1 := hBridge42.trans hBridge41
  have hInteger44 : (4 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS03.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (4137988479 : Int) * 274877906944 = (4137988479 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (4137988479) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-184033427277 : Int) * 274877906944 + (4137988479 : Int) * 549755813888) * ((1 * 2 ^ 77 : Nat) : Int) = (-48311840073500785115136 : Int) * 549755813888 * 274877906944 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS03.v.lo + (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-48311840073500785115136) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351514900638 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48311840073500785115136 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48311840073500785115136 : Int) * 1099511627776 < ((-351514900638 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS03.v.lo + (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-351514900638) 1099511627776 := FourierCross.rdnCert (-351514900638 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (16551953917 : Int) * 1099511627776 = (16551953917 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (16551953917) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-184033427275 : Int) * 1099511627776 + (16551953917 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193247360291254361391104 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS03.v.hi + (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-193247360291254361391104) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger52 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-351514900633 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193247360291254361391104 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger68 : (-193247360291254361391104 : Int) * 1099511627776 ≤ (-351514900633 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS03.v.hi + (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-351514900633) 1099511627776 := FourierCross.rupCert (-351514900633 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (4137988479 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge73 : (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (16551953917 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS03.c1 = q11LiteralEndpointPi082FS04.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS03.c1) - q11LiteralEndpointPi082FS03.c0) = q11LiteralEndpointPi082FS04.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS03.s1 = q11LiteralEndpointPi082FS04.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS03.s1) - q11LiteralEndpointPi082FS03.s0) = q11LiteralEndpointPi082FS04.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-351514900638 : Int) * 549755813888 = (-175757450319 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS03.v.lo + (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralEndpointPi082FS04.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger60 hInteger52 hInteger95
  have hInteger97 : (-351514900633 : Int) * 1099511627776 = (-351514900633 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS03.v.hi + (q11LiteralEndpointPi082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralEndpointPi082FS04.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger60 hInteger60 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralEndpointPi082FS04.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger60 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralEndpointPi082FS04.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger60 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS05 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-86931100605 : Rat) / 274877906944), ((-173862201207 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 5 = q11LiteralEndpointPi082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 4 q11LiteralEndpointPi082FS04 q11LiteralEndpointPi082FS05
    q11LiteralEndpointPi082FS04_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS05.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS05.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS05.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS05.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS05.v.lo = N3.frac (-86931100605) 274877906944 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS05.v.hi = N3.frac (-173862201207) 549755813888 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS05.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS05.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS04.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS04.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS04.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS04.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS04.v.lo = N3.frac (-175757450319) 549755813888 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS04.v.hi = N3.frac (-351514900633) 1099511627776 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS04.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS04.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS04.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS04.c1) - q11LiteralEndpointPi082FS04.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS04.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS04.s1) - q11LiteralEndpointPi082FS04.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge41 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (5 : Int)
  have hBridge42 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((4 : Nat) : Rat) + 1) = N3.frac (5) 1 := hBridge42.trans hBridge41
  have hInteger44 : (5 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS04.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-1895249109 : Int) * 549755813888 = (1895249109 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (1895249109) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-175757450319 : Int) * 549755813888 + (1895249109 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (-95581755930562768404480 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS04.v.lo + (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-95581755930562768404480) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-347724402420 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (-95581755930562768404480 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-95581755930562768404480 : Int) * 1099511627776 < ((-347724402420 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS04.v.lo + (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-347724402420) 1099511627776 := FourierCross.rdnCert (-347724402420 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (-3790498219 : Int) * 1099511627776 = (3790498219 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (3790498219) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-351514900633 : Int) * 1099511627776 + (3790498219 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-382327023715654003851264 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS04.v.hi + (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-382327023715654003851264) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-347724402414 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-382327023715654003851264 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-382327023715654003851264 : Int) * 1099511627776 ≤ (-347724402414 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS04.v.hi + (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-347724402414) 1099511627776 := FourierCross.rupCert (-347724402414 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-3790498219 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-1895249109 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS04.c1 = q11LiteralEndpointPi082FS05.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS04.c1) - q11LiteralEndpointPi082FS04.c0) = q11LiteralEndpointPi082FS05.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS04.s1 = q11LiteralEndpointPi082FS05.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS04.s1) - q11LiteralEndpointPi082FS04.s0) = q11LiteralEndpointPi082FS05.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-347724402420 : Int) * 274877906944 = (-86931100605 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS04.v.lo + (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralEndpointPi082FS05.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger94 hInteger95
  have hInteger97 : (-347724402414 : Int) * 549755813888 = (-173862201207 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS04.v.hi + (q11LiteralEndpointPi082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralEndpointPi082FS05.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralEndpointPi082FS05.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralEndpointPi082FS05.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS06 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-178174406399 : Rat) / 549755813888), ((-356348812791 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 6 = q11LiteralEndpointPi082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 5 q11LiteralEndpointPi082FS05 q11LiteralEndpointPi082FS06
    q11LiteralEndpointPi082FS05_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS06.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS06.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS06.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS06.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS06.v.lo = N3.frac (-178174406399) 549755813888 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS06.v.hi = N3.frac (-356348812791) 1099511627776 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS06.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS06.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS05.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS05.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS05.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS05.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS05.v.lo = N3.frac (-86931100605) 274877906944 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS05.v.hi = N3.frac (-173862201207) 549755813888 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS05.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS05.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS05.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS05.c1) - q11LiteralEndpointPi082FS05.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS05.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS05.s1) - q11LiteralEndpointPi082FS05.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge41 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (6 : Int)
  have hBridge42 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((5 : Nat) : Rat) + 1) = N3.frac (6) 1 := hBridge42.trans hBridge41
  have hInteger44 : (6 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS05.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-4312205189 : Int) * 549755813888 = (-4312205189 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-4312205189) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-86931100605 : Int) * 549755813888 + (-4312205189 : Int) * 274877906944) * ((1 * 2 ^ 77 : Nat) : Int) = (-48976207901946760134656 : Int) * 274877906944 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS05.v.lo + (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-48976207901946760134656) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-356348812798 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48976207901946760134656 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48976207901946760134656 : Int) * 1099511627776 < ((-356348812798 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS05.v.lo + (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-356348812798) 1099511627776 := FourierCross.rdnCert (-356348812798 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (-8624410377 : Int) * 1099511627776 = (-8624410377 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-8624410377) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-173862201207 : Int) * 1099511627776 + (-8624410377 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-195904831603938749841408 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS05.v.hi + (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-195904831603938749841408) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-356348812791 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-195904831603938749841408 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger68 : (-195904831603938749841408 : Int) * 1099511627776 ≤ (-356348812791 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS05.v.hi + (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-356348812791) 1099511627776 := FourierCross.rupCert (-356348812791 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-4312205189 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-8624410377 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS05.c1 = q11LiteralEndpointPi082FS06.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS05.c1) - q11LiteralEndpointPi082FS05.c0) = q11LiteralEndpointPi082FS06.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS05.s1 = q11LiteralEndpointPi082FS06.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS05.s1) - q11LiteralEndpointPi082FS05.s0) = q11LiteralEndpointPi082FS06.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-356348812798 : Int) * 549755813888 = (-178174406399 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS05.v.lo + (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralEndpointPi082FS06.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger60 hInteger49 hInteger95
  have hInteger97 : (-356348812791 : Int) * 1099511627776 = (-356348812791 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS05.v.hi + (q11LiteralEndpointPi082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralEndpointPi082FS06.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger60 hInteger60 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralEndpointPi082FS06.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger60 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralEndpointPi082FS06.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger60 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS07 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-2737252793 : Rat) / 8589934592), ((-43796044687 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 7 = q11LiteralEndpointPi082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 6 q11LiteralEndpointPi082FS06 q11LiteralEndpointPi082FS07
    q11LiteralEndpointPi082FS06_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS07.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS07.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS07.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS07.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS07.v.lo = N3.frac (-2737252793) 8589934592 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS07.v.hi = N3.frac (-43796044687) 137438953472 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS07.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS07.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS06.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS06.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS06.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS06.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS06.v.lo = N3.frac (-178174406399) 549755813888 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS06.v.hi = N3.frac (-356348812791) 1099511627776 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS06.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS06.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS06.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS06.c1) - q11LiteralEndpointPi082FS06.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS06.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS06.s1) - q11LiteralEndpointPi082FS06.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge41 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (7 : Int)
  have hBridge42 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((6 : Nat) : Rat) + 1) = N3.frac (7) 1 := hBridge42.trans hBridge41
  have hInteger44 : (7 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS06.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-2990227647 : Int) * 549755813888 = (2990227647 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (2990227647) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-178174406399 : Int) * 549755813888 + (2990227647 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (-96308520770106636107776 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS06.v.lo + (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-96308520770106636107776) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-350368357504 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (-96308520770106636107776 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-96308520770106636107776 : Int) * 1099511627776 < ((-350368357504 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS06.v.lo + (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-350368357504) 1099511627776 := FourierCross.rdnCert (-350368357504 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (-5980455295 : Int) * 1099511627776 = (5980455295 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (5980455295) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-356348812791 : Int) * 1099511627776 + (5980455295 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-385234083071630451408896 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS06.v.hi + (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-385234083071630451408896) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-350368357496 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-385234083071630451408896 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-385234083071630451408896 : Int) * 1099511627776 ≤ (-350368357496 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS06.v.hi + (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-350368357496) 1099511627776 := FourierCross.rupCert (-350368357496 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-5980455295 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-2990227647 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS06.c1 = q11LiteralEndpointPi082FS07.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS06.c1) - q11LiteralEndpointPi082FS06.c0) = q11LiteralEndpointPi082FS07.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS06.s1 = q11LiteralEndpointPi082FS07.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS06.s1) - q11LiteralEndpointPi082FS06.s0) = q11LiteralEndpointPi082FS07.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-350368357504 : Int) * 8589934592 = (-2737252793 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS06.v.lo + (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralEndpointPi082FS07.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger94 hInteger95
  have hInteger97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger98 : (-350368357496 : Int) * 137438953472 = (-43796044687 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS06.v.hi + (q11LiteralEndpointPi082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralEndpointPi082FS07.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger97 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralEndpointPi082FS07.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralEndpointPi082FS07.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge99, hBridge101, hBridge102⟩

end Li2Lean.P0.Q11Data
end
