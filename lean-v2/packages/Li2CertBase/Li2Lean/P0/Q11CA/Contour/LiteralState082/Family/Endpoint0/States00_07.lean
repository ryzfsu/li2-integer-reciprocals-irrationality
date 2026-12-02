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
def q11LiteralEndpoint0082FS00 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 0 = q11LiteralEndpoint0082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) q11LiteralEndpoint0082FS00 ?_
  have hBridge1 : q11LiteralEndpoint0082FS00.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS00.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS00.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS00.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS00.v.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS00.v.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS00.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS00.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hInteger14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger15 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge16 : (1 : Rat) = q11LiteralEndpoint0082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInteger14 hInteger14 hInteger15
  have hBridge17 : (1 : Rat) = q11LiteralEndpoint0082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInteger14 hInteger14 hInteger15
  have hInteger18 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) = q11LiteralEndpoint0082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInteger14 hInteger14 hInteger18
  have hBridge20 : (0 : Rat) = q11LiteralEndpoint0082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInteger14 hInteger14 hInteger18
  have hBridge21 : (0 : Rat) = q11LiteralEndpoint0082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInteger14 hInteger14 hInteger18
  have hBridge22 : (0 : Rat) = q11LiteralEndpoint0082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInteger14 hInteger14 hInteger18
  have hBridge23 : (0 : Rat) = q11LiteralEndpoint0082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInteger14 hInteger14 hInteger18
  have hBridge24 : (0 : Rat) = q11LiteralEndpoint0082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInteger14 hInteger14 hInteger18
  simp only [q11FSFields081, pt]
  exact ⟨hBridge16, hBridge17, hBridge19, hBridge20, hBridge21, hBridge22, hBridge23, hBridge24⟩
def q11LiteralEndpoint0082FS01 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((470844197227 : Rat) / 1099511627776), ((470844197229 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 1 = q11LiteralEndpoint0082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 0 q11LiteralEndpoint0082FS00 q11LiteralEndpoint0082FS01
    q11LiteralEndpoint0082FS00_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS01.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS01.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS01.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS01.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS01.v.lo = N3.frac (470844197227) 1099511627776 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS01.v.hi = N3.frac (470844197229) 1099511627776 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS01.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS01.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS00.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS00.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS00.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS00.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS00.v.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS00.v.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS00.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS00.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS00.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS00.c1) - q11LiteralEndpoint0082FS00.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS00.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS00.s1) - q11LiteralEndpoint0082FS00.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge40 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge41 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((0 : Nat) : Rat) + 1) = N3.frac (1) 1 := hBridge41.trans hBridge40
  have hInteger43 : (1 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS00.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (470844197227 : Int) * 1099511627776 = (470844197227 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (470844197227) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : ((0 : Int) * 1099511627776 + (470844197227 : Int) * 1) * 1099511627776 = (470844197227 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11LiteralEndpoint0082FS00.v.lo + (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (470844197227) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger51)
  have hInteger53 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger54 : (470844197227 : Int) * 1099511627776 ≤ (470844197227 : Int) * 1099511627776 := by decide +kernel
  have hInteger55 : (470844197227 : Int) * 1099511627776 < ((470844197227 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge56 : (rdn (q11LiteralEndpoint0082FS00.v.lo + (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (470844197227) 1099511627776 := FourierCross.rdnCert (470844197227 : Int) hInteger53 hBridge52 hInteger54 hInteger55
  have hInteger57 : (1 : Int) * (470844197229 : Int) * 1099511627776 = (470844197229 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge58 : (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (470844197229) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger57)
  have hInteger59 : ((0 : Int) * 1099511627776 + (470844197229 : Int) * 1) * 1099511627776 = (470844197229 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS00.v.hi + (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (470844197229) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge58).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger59)
  have hInteger61 : ((470844197229 : Int) - 1) * 1099511627776 < (470844197229 : Int) * 1099511627776 := by decide +kernel
  have hInteger62 : (470844197229 : Int) * 1099511627776 ≤ (470844197229 : Int) * 1099511627776 := by decide +kernel
  have hBridge63 : (rup (q11LiteralEndpoint0082FS00.v.hi + (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (470844197229) 1099511627776 := FourierCross.rupCert (470844197229 : Int) hInteger53 hBridge60 hInteger61 hInteger62
  have hInteger64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger64
  have hInteger66 : (0 : Int) * (470844197227 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge67 : (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger66)
  have hInteger68 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge69 : (q11LiteralEndpoint0082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge67).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger70 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger71 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge72 : (rdn (q11LiteralEndpoint0082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger53 hBridge69 hInteger70 hInteger71
  have hInteger73 : (0 : Int) * (470844197229 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger73)
  have hBridge75 : (q11LiteralEndpoint0082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge74).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger76 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge77 : (rup (q11LiteralEndpoint0082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger53 hBridge75 hInteger76 hInteger70
  have hInteger78 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge79 : q11LiteralEndpoint0082FS00.c1 = q11LiteralEndpoint0082FS01.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger78
  have hBridge80 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS00.c1) - q11LiteralEndpoint0082FS00.c0) = q11LiteralEndpoint0082FS01.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger78
  have hInteger81 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge82 : q11LiteralEndpoint0082FS00.s1 = q11LiteralEndpoint0082FS01.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger81
  have hBridge83 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS00.s1) - q11LiteralEndpoint0082FS00.s0) = q11LiteralEndpoint0082FS01.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger81
  have hInteger84 : (470844197227 : Int) * 1099511627776 = (470844197227 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rdn (q11LiteralEndpoint0082FS00.v.lo + (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralEndpoint0082FS01.v.lo := by simpa only [hBridge56, hBridge5] using N3.eq hInteger48 hInteger48 hInteger84
  have hInteger86 : (470844197229 : Int) * 1099511627776 = (470844197229 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpoint0082FS00.v.hi + (q11LiteralEndpoint0082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralEndpoint0082FS01.v.hi := by simpa only [hBridge63, hBridge6] using N3.eq hInteger48 hInteger48 hInteger86
  have hInteger88 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge89 : (rdn (q11LiteralEndpoint0082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralEndpoint0082FS01.d.lo := by simpa only [hBridge72, hBridge7] using N3.eq hInteger48 hInteger28 hInteger88
  have hBridge90 : (rup (q11LiteralEndpoint0082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralEndpoint0082FS01.d.hi := by simpa only [hBridge77, hBridge8] using N3.eq hInteger48 hInteger28 hInteger88
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge65]
  exact ⟨hBridge79, hBridge80, hBridge82, hBridge83, hBridge85, hBridge87, hBridge89, hBridge90⟩
def q11LiteralEndpoint0082FS02 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((638167734771 : Rat) / 1099511627776), ((319083867387 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 2 = q11LiteralEndpoint0082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 1 q11LiteralEndpoint0082FS01 q11LiteralEndpoint0082FS02
    q11LiteralEndpoint0082FS01_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS02.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS02.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS02.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS02.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS02.v.lo = N3.frac (638167734771) 1099511627776 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS02.v.hi = N3.frac (319083867387) 549755813888 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS02.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS02.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS01.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS01.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS01.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS01.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS01.v.lo = N3.frac (470844197227) 1099511627776 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS01.v.hi = N3.frac (470844197229) 1099511627776 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS01.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS01.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS01.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS01.c1) - q11LiteralEndpoint0082FS01.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS01.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS01.s1) - q11LiteralEndpoint0082FS01.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge40 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge41 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((1 : Nat) : Rat) + 1) = N3.frac (2) 1 := hBridge41.trans hBridge40
  have hBridge43 : ((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger44 : 0 < (1 : Int) := by decide +kernel
  have hInteger45 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge46 : (0 : Rat) ≤ q11LiteralEndpoint0082FS01.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger44 hInteger44 hInteger45
  have hInteger47 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger48 : (1 : Int) * (20915442193 : Int) * 137438953472 = (20915442193 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge49 : (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (20915442193) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger47 hInteger47 hInteger48)
  have hInteger50 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger51 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((470844197227 : Int) * 137438953472 + (20915442193 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (87709105606523105574912 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS01.v.lo + (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (87709105606523105574912) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge49).trans (N3.add hInteger50 hInteger47 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (638167734771 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (87709105606523105574912 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (87709105606523105574912 : Int) * 1099511627776 < ((638167734771 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS01.v.lo + (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (638167734771) 1099511627776 := FourierCross.rdnCert (638167734771 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (1 : Int) * (167323537545 : Int) * 1099511627776 = (167323537545 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge59 : (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (167323537545) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger50 hInteger50 hInteger58)
  have hInteger60 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger61 : ((470844197229 : Int) * 1099511627776 + (167323537545 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (701672844855483379482624 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge62 : (q11LiteralEndpoint0082FS01.v.hi + (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (701672844855483379482624) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge59).trans (N3.add hInteger50 hInteger50 hInteger60 hInteger61)
  have hInteger63 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((638167734774 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (701672844855483379482624 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger65 : (701672844855483379482624 : Int) * 1099511627776 ≤ (638167734774 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge66 : (rup (q11LiteralEndpoint0082FS01.v.hi + (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (638167734774) 1099511627776 := FourierCross.rupCert (638167734774 : Int) hInteger63 hBridge62 hInteger64 hInteger65
  have hInteger67 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge68 : (0 : Rat) ≤ ((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) := by simpa only [hBridge11, hBridge43] using N3.le hInteger44 hInteger44 hInteger67
  have hInteger69 : (0 : Int) * (20915442193 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge70 : (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge24).trans (N3.mul hInteger28 hInteger47 hInteger47 hInteger69)
  have hInteger71 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge72 : (q11LiteralEndpoint0082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge70).trans (N3.add hInteger28 hInteger47 hInteger47 hInteger71)
  have hInteger73 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger74 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge76 : (rdn (q11LiteralEndpoint0082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger73 hBridge72 hInteger74 hInteger75
  have hInteger77 : (0 : Int) * (167323537545 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge78 : (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge27).trans (N3.mul hInteger28 hInteger50 hInteger50 hInteger77)
  have hInteger79 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (q11LiteralEndpoint0082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge78).trans (N3.add hInteger28 hInteger50 hInteger50 hInteger79)
  have hInteger81 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger82 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger83 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge84 : (rup (q11LiteralEndpoint0082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger81 hBridge80 hInteger82 hInteger83
  have hInteger85 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge86 : q11LiteralEndpoint0082FS01.c1 = q11LiteralEndpoint0082FS02.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger85
  have hBridge87 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS01.c1) - q11LiteralEndpoint0082FS01.c0) = q11LiteralEndpoint0082FS02.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger85
  have hInteger88 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpoint0082FS01.s1 = q11LiteralEndpoint0082FS02.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger88
  have hBridge90 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS01.s1) - q11LiteralEndpoint0082FS01.s0) = q11LiteralEndpoint0082FS02.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger91 : (638167734771 : Int) * 1099511627776 = (638167734771 : Int) * 1099511627776 := by decide +kernel
  have hBridge92 : (rdn (q11LiteralEndpoint0082FS01.v.lo + (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralEndpoint0082FS02.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger50 hInteger50 hInteger91
  have hInteger93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger94 : (638167734774 : Int) * 549755813888 = (319083867387 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpoint0082FS01.v.hi + (q11LiteralEndpoint0082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralEndpoint0082FS02.v.hi := by simpa only [hBridge66, hBridge6] using N3.eq hInteger50 hInteger93 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpoint0082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralEndpoint0082FS02.d.lo := by simpa only [hBridge76, hBridge7] using N3.eq hInteger50 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpoint0082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralEndpoint0082FS02.d.hi := by simpa only [hBridge84, hBridge8] using N3.eq hInteger50 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge46, if_pos hBridge68]
  exact ⟨hBridge86, hBridge87, hBridge89, hBridge90, hBridge92, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpoint0082FS03 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((702713929639 : Rat) / 1099511627776), ((702713929643 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 3 = q11LiteralEndpoint0082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 2 q11LiteralEndpoint0082FS02 q11LiteralEndpoint0082FS03
    q11LiteralEndpoint0082FS02_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS03.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS03.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS03.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS03.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS03.v.lo = N3.frac (702713929639) 1099511627776 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS03.v.hi = N3.frac (702713929643) 1099511627776 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS03.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS03.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS02.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS02.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS02.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS02.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS02.v.lo = N3.frac (638167734771) 1099511627776 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS02.v.hi = N3.frac (319083867387) 549755813888 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS02.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS02.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS02.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS02.c1) - q11LiteralEndpoint0082FS02.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS02.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS02.s1) - q11LiteralEndpoint0082FS02.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge40 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (3 : Int)
  have hBridge41 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((2 : Nat) : Rat) + 1) = N3.frac (3) 1 := hBridge41.trans hBridge40
  have hInteger43 : (3 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS02.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (16136548717 : Int) * 274877906944 = (16136548717 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (16136548717) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((638167734771 : Int) * 274877906944 + (16136548717 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (193160534159561605513216 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS02.v.lo + (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (193160534159561605513216) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (702713929639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193160534159561605513216 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (193160534159561605513216 : Int) * 1099511627776 < ((702713929639 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS02.v.lo + (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (702713929639) 1099511627776 := FourierCross.rdnCert (702713929639 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (64546194869 : Int) * 1099511627776 = (64546194869 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (64546194869) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((319083867387 : Int) * 1099511627776 + (64546194869 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (386321068321322234281984 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS02.v.hi + (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (386321068321322234281984) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger51 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((702713929643 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (386321068321322234281984 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (386321068321322234281984 : Int) * 1099511627776 ≤ (702713929643 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS02.v.hi + (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (702713929643) 1099511627776 := FourierCross.rupCert (702713929643 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (16136548717 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge72 : (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (64546194869 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS02.c1 = q11LiteralEndpoint0082FS03.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS02.c1) - q11LiteralEndpoint0082FS02.c0) = q11LiteralEndpoint0082FS03.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS02.s1 = q11LiteralEndpoint0082FS03.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS02.s1) - q11LiteralEndpoint0082FS02.s0) = q11LiteralEndpoint0082FS03.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (702713929639 : Int) * 1099511627776 = (702713929639 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS02.v.lo + (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralEndpoint0082FS03.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger93
  have hInteger95 : (702713929643 : Int) * 1099511627776 = (702713929643 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS02.v.hi + (q11LiteralEndpoint0082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralEndpoint0082FS03.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger51 hInteger51 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralEndpoint0082FS03.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralEndpoint0082FS03.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS04 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((719265883555 : Rat) / 1099511627776), ((89908235445 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 4 = q11LiteralEndpoint0082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 3 q11LiteralEndpoint0082FS03 q11LiteralEndpoint0082FS04
    q11LiteralEndpoint0082FS03_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS04.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS04.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS04.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS04.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS04.v.lo = N3.frac (719265883555) 1099511627776 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS04.v.hi = N3.frac (89908235445) 137438953472 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS04.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS04.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS03.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS03.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS03.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS03.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS03.v.lo = N3.frac (702713929639) 1099511627776 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS03.v.hi = N3.frac (702713929643) 1099511627776 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS03.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS03.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS03.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS03.c1) - q11LiteralEndpoint0082FS03.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS03.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS03.s1) - q11LiteralEndpoint0082FS03.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge40 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (4 : Int)
  have hBridge41 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((3 : Nat) : Rat) + 1) = N3.frac (4) 1 := hBridge41.trans hBridge40
  have hInteger43 : (4 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS03.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (4137988479 : Int) * 274877906944 = (4137988479 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (4137988479) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((702713929639 : Int) * 274877906944 + (4137988479 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (197710300607825229905920 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS03.v.lo + (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (197710300607825229905920) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (719265883555 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (197710300607825229905920 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (197710300607825229905920 : Int) * 1099511627776 < ((719265883555 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS03.v.lo + (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (719265883555) 1099511627776 := FourierCross.rdnCert (719265883555 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (16551953917 : Int) * 1099511627776 = (16551953917 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (16551953917) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((702713929643 : Int) * 1099511627776 + (16551953917 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (790841202436798477762560 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS03.v.hi + (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (790841202436798477762560) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((719265883560 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (790841202436798477762560 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (790841202436798477762560 : Int) * 1099511627776 ≤ (719265883560 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS03.v.hi + (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (719265883560) 1099511627776 := FourierCross.rupCert (719265883560 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (4137988479 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge71 : (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (16551953917 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS03.c1 = q11LiteralEndpoint0082FS04.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS03.c1) - q11LiteralEndpoint0082FS03.c0) = q11LiteralEndpoint0082FS04.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS03.s1 = q11LiteralEndpoint0082FS04.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS03.s1) - q11LiteralEndpoint0082FS03.s0) = q11LiteralEndpoint0082FS04.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (719265883555 : Int) * 1099511627776 = (719265883555 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS03.v.lo + (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralEndpoint0082FS04.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (719265883560 : Int) * 137438953472 = (89908235445 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS03.v.hi + (q11LiteralEndpoint0082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralEndpoint0082FS04.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger94 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralEndpoint0082FS04.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralEndpoint0082FS04.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS05 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((89434423167 : Rat) / 137438953472), ((357737692671 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 5 = q11LiteralEndpoint0082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 4 q11LiteralEndpoint0082FS04 q11LiteralEndpoint0082FS05
    q11LiteralEndpoint0082FS04_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS05.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS05.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS05.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS05.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS05.v.lo = N3.frac (89434423167) 137438953472 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS05.v.hi = N3.frac (357737692671) 549755813888 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS05.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS05.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS04.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS04.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS04.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS04.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS04.v.lo = N3.frac (719265883555) 1099511627776 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS04.v.hi = N3.frac (89908235445) 137438953472 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS04.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS04.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS04.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS04.c1) - q11LiteralEndpoint0082FS04.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS04.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS04.s1) - q11LiteralEndpoint0082FS04.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge40 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (5 : Int)
  have hBridge41 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((4 : Nat) : Rat) + 1) = N3.frac (5) 1 := hBridge41.trans hBridge40
  have hInteger43 : (5 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS04.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-3790498219 : Int) * 1099511627776 = (-3790498219 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-3790498219) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((719265883555 : Int) * 1099511627776 + (-3790498219 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (786673505564446200692736 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS04.v.lo + (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (786673505564446200692736) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (715475385336 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (786673505564446200692736 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (786673505564446200692736 : Int) * 1099511627776 < ((715475385336 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS04.v.lo + (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (715475385336) 1099511627776 := FourierCross.rdnCert (715475385336 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-1895249109 : Int) * 549755813888 = (-1895249109 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-1895249109) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((89908235445 : Int) * 549755813888 + (-1895249109 : Int) * 137438953472) * ((1 * 2 ^ 76 : Nat) : Int) = (49167094098190204403712 : Int) * 137438953472 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS04.v.hi + (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (49167094098190204403712) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger58 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((715475385342 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (49167094098190204403712 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger67 : (49167094098190204403712 : Int) * 1099511627776 ≤ (715475385342 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS04.v.hi + (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (715475385342) 1099511627776 := FourierCross.rupCert (715475385342 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-3790498219 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-1895249109 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS04.c1 = q11LiteralEndpoint0082FS05.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS04.c1) - q11LiteralEndpoint0082FS04.c0) = q11LiteralEndpoint0082FS05.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS04.s1 = q11LiteralEndpoint0082FS05.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS04.s1) - q11LiteralEndpoint0082FS04.s0) = q11LiteralEndpoint0082FS05.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (715475385336 : Int) * 137438953472 = (89434423167 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS04.v.lo + (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralEndpoint0082FS05.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger61 hInteger93
  have hInteger95 : (715475385342 : Int) * 549755813888 = (357737692671 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS04.v.hi + (q11LiteralEndpoint0082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralEndpoint0082FS05.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger58 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralEndpoint0082FS05.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralEndpoint0082FS05.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS06 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((353425487479 : Rat) / 549755813888), ((706850974965 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 6 = q11LiteralEndpoint0082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 5 q11LiteralEndpoint0082FS05 q11LiteralEndpoint0082FS06
    q11LiteralEndpoint0082FS05_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS06.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS06.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS06.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS06.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS06.v.lo = N3.frac (353425487479) 549755813888 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS06.v.hi = N3.frac (706850974965) 1099511627776 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS06.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS06.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS05.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS05.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS05.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS05.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS05.v.lo = N3.frac (89434423167) 137438953472 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS05.v.hi = N3.frac (357737692671) 549755813888 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS05.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS05.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS05.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS05.c1) - q11LiteralEndpoint0082FS05.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS05.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS05.s1) - q11LiteralEndpoint0082FS05.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge40 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (6 : Int)
  have hBridge41 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((5 : Nat) : Rat) + 1) = N3.frac (6) 1 := hBridge41.trans hBridge40
  have hInteger43 : (6 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS05.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-4312205189 : Int) * 549755813888 = (-4312205189 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-4312205189) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((89434423167 : Int) * 549755813888 + (-4312205189 : Int) * 137438953472) * ((1 * 2 ^ 76 : Nat) : Int) = (48574429129445199577088 : Int) * 137438953472 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS05.v.lo + (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (48574429129445199577088) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (706850974958 : Int) * ((1 * 2 ^ 76 : Nat) : Int) ≤ (48574429129445199577088 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (48574429129445199577088 : Int) * 1099511627776 < ((706850974958 : Int) + 1) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS05.v.lo + (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (706850974958) 1099511627776 := FourierCross.rdnCert (706850974958 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-8624410377 : Int) * 1099511627776 = (-8624410377 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-8624410377) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((357737692671 : Int) * 1099511627776 + (-8624410377 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (388595433039409887313920 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS05.v.hi + (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (388595433039409887313920) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger48 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((706850974965 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (388595433039409887313920 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (388595433039409887313920 : Int) * 1099511627776 ≤ (706850974965 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS05.v.hi + (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (706850974965) 1099511627776 := FourierCross.rupCert (706850974965 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-4312205189 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-8624410377 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS05.c1 = q11LiteralEndpoint0082FS06.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS05.c1) - q11LiteralEndpoint0082FS05.c0) = q11LiteralEndpoint0082FS06.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS05.s1 = q11LiteralEndpoint0082FS06.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS05.s1) - q11LiteralEndpoint0082FS05.s0) = q11LiteralEndpoint0082FS06.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (706850974958 : Int) * 549755813888 = (353425487479 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS05.v.lo + (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralEndpoint0082FS06.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger48 hInteger93
  have hInteger95 : (706850974965 : Int) * 1099511627776 = (706850974965 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS05.v.hi + (q11LiteralEndpoint0082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralEndpoint0082FS06.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger59 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralEndpoint0082FS06.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralEndpoint0082FS06.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS07 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((700870519663 : Rat) / 1099511627776), ((700870519671 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 7 = q11LiteralEndpoint0082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 6 q11LiteralEndpoint0082FS06 q11LiteralEndpoint0082FS07
    q11LiteralEndpoint0082FS06_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS07.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS07.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS07.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS07.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS07.v.lo = N3.frac (700870519663) 1099511627776 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS07.v.hi = N3.frac (700870519671) 1099511627776 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS07.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS07.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS06.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS06.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS06.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS06.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS06.v.lo = N3.frac (353425487479) 549755813888 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS06.v.hi = N3.frac (706850974965) 1099511627776 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS06.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS06.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS06.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS06.c1) - q11LiteralEndpoint0082FS06.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS06.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS06.s1) - q11LiteralEndpoint0082FS06.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge40 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (7 : Int)
  have hBridge41 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((6 : Nat) : Rat) + 1) = N3.frac (7) 1 := hBridge41.trans hBridge40
  have hInteger43 : (7 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS06.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-5980455295 : Int) * 1099511627776 = (-5980455295 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-5980455295) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((353425487479 : Int) * 1099511627776 + (-5980455295 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (385307642967438072479744 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS06.v.lo + (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (385307642967438072479744) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (700870519663 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (385307642967438072479744 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (385307642967438072479744 : Int) * 1099511627776 < ((700870519663 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS06.v.lo + (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (700870519663) 1099511627776 := FourierCross.rdnCert (700870519663 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (-2990227647 : Int) * 549755813888 = (-2990227647 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-2990227647) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : ((706850974965 : Int) * 549755813888 + (-2990227647 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (385307642971836118990848 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge62 : (q11LiteralEndpoint0082FS06.v.hi + (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (385307642971836118990848) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger51 hInteger52 hInteger61)
  have hInteger63 : ((700870519671 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (385307642971836118990848 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger64 : (385307642971836118990848 : Int) * 1099511627776 ≤ (700870519671 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge65 : (rup (q11LiteralEndpoint0082FS06.v.hi + (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (700870519671) 1099511627776 := FourierCross.rupCert (700870519671 : Int) hInteger55 hBridge62 hInteger63 hInteger64
  have hInteger66 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge67 : (0 : Rat) ≤ ((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger66
  have hInteger68 : (0 : Int) * (-5980455295 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge69 : (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger70 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11LiteralEndpoint0082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge69).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger73 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge75 : (rdn (q11LiteralEndpoint0082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger72 hBridge71 hInteger73 hInteger74
  have hInteger76 : (0 : Int) * (-2990227647 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge77 : (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger76)
  have hInteger78 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (q11LiteralEndpoint0082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge77).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger81 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger82 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpoint0082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger80 hBridge79 hInteger81 hInteger82
  have hInteger84 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpoint0082FS06.c1 = q11LiteralEndpoint0082FS07.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hBridge86 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS06.c1) - q11LiteralEndpoint0082FS06.c0) = q11LiteralEndpoint0082FS07.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger87 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS06.s1 = q11LiteralEndpoint0082FS07.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS06.s1) - q11LiteralEndpoint0082FS06.s0) = q11LiteralEndpoint0082FS07.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (700870519663 : Int) * 1099511627776 = (700870519663 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpoint0082FS06.v.lo + (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralEndpoint0082FS07.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger90
  have hInteger92 : (700870519671 : Int) * 1099511627776 = (700870519671 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS06.v.hi + (q11LiteralEndpoint0082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralEndpoint0082FS07.v.hi := by simpa only [hBridge65, hBridge6] using N3.eq hInteger48 hInteger48 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralEndpoint0082FS07.d.lo := by simpa only [hBridge75, hBridge7] using N3.eq hInteger48 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralEndpoint0082FS07.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger48 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge67]
  exact ⟨hBridge85, hBridge86, hBridge88, hBridge89, hBridge91, hBridge93, hBridge95, hBridge96⟩

end Li2Lean.P0.Q11Data
end
