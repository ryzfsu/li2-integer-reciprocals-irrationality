/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States40_47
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
def q11LiteralEndpoint0082FS48 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704348654341 : Rat) / 1099511627776), ((704348654393 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS48_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 48 = q11LiteralEndpoint0082FS48 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 47 q11LiteralEndpoint0082FS47 q11LiteralEndpoint0082FS48
    q11LiteralEndpoint0082FS47_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS48.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS48.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS48.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS48.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS48.v.lo = N3.frac (704348654341) 1099511627776 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS48.v.hi = N3.frac (704348654393) 1099511627776 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS48.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS48.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS47.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS47.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS47.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS47.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS47.v.lo = N3.frac (88043575955) 137438953472 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS47.v.hi = N3.frac (704348607691) 1099511627776 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS47.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS47.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((46701 : Rat) / 1099511627776) = N3.frac (46701) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 47 (pt 0)).lo = ((46701 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 47 (pt 0)).lo = N3.frac (46701) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((23351 : Rat) / 549755813888) = N3.frac (23351) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 47 (pt 0)).hi = ((23351 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 47 (pt 0)).hi = N3.frac (23351) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS47.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS47.c1) - q11LiteralEndpoint0082FS47.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS47.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS47.s1) - q11LiteralEndpoint0082FS47.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (47 : Nat) + 1 = 48 := by decide +kernel
  have hBridge40 : (48 : Rat) = N3.frac (48) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (48 : Int)
  have hBridge41 : (((47 : Nat) : Rat) + 1) = (48 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((47 : Nat) : Rat) + 1) = N3.frac (48) 1 := hBridge41.trans hBridge40
  have hInteger43 : (48 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS47.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (46701 : Int) * 1099511627776 = (46701 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo) = N3.frac (46701) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((88043575955 : Int) * 1099511627776 + (46701 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (96804941932038509821952 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS47.v.lo + (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo)) = N3.frac (96804941932038509821952) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704348654341 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96804941932038509821952 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96804941932038509821952 : Int) * 1099511627776 < ((704348654341 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS47.v.lo + (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo))) = N3.frac (704348654341) 1099511627776 := FourierCross.rdnCert (704348654341 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (23351 : Int) * 549755813888 = (23351 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi) = N3.frac (23351) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((704348607691 : Int) * 549755813888 + (23351 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387219767756741341609984 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS47.v.hi + (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi)) = N3.frac (387219767756741341609984) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger48 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704348654393 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387219767756741341609984 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (387219767756741341609984 : Int) * 1099511627776 ≤ (704348654393 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS47.v.hi + (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi))) = N3.frac (704348654393) 1099511627776 := FourierCross.rupCert (704348654393 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (46701 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS47.d.lo + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS47.d.lo + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (23351 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS47.d.hi + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS47.d.hi + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS47.c1 = q11LiteralEndpoint0082FS48.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS47.c1) - q11LiteralEndpoint0082FS47.c0) = q11LiteralEndpoint0082FS48.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS47.s1 = q11LiteralEndpoint0082FS48.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS47.s1) - q11LiteralEndpoint0082FS47.s0) = q11LiteralEndpoint0082FS48.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704348654341 : Int) * 1099511627776 = (704348654341 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS47.v.lo + (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo))) = q11LiteralEndpoint0082FS48.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger93
  have hInteger95 : (704348654393 : Int) * 1099511627776 = (704348654393 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS47.v.hi + (q11LiteralEndpoint0082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi))) = q11LiteralEndpoint0082FS48.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS47.d.lo + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo))) = q11LiteralEndpoint0082FS48.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS47.d.hi + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi))) = q11LiteralEndpoint0082FS48.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩

end Li2Lean.P0.Q11Data
end
