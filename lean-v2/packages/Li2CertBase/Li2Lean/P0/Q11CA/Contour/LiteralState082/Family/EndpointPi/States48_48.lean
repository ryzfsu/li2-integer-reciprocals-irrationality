/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States40_47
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
def q11LiteralEndpointPi082FS48 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-88045298729 : Rat) / 274877906944), ((-22011324679 : Rat) / 68719476736)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS48_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 48 = q11LiteralEndpointPi082FS48 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 47 q11LiteralEndpointPi082FS47 q11LiteralEndpointPi082FS48
    q11LiteralEndpointPi082FS47_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS48.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS48.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS48.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS48.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS48.v.lo = N3.frac (-88045298729) 274877906944 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS48.v.hi = N3.frac (-22011324679) 68719476736 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS48.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS48.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS47.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS47.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS47.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS47.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS47.v.lo = N3.frac (-352181241617) 1099511627776 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS47.v.hi = N3.frac (-176090620783) 549755813888 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS47.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS47.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((46701 : Rat) / 1099511627776) = N3.frac (46701) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 47 (pt 0)).lo = ((46701 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 47 (pt 0)).lo = N3.frac (46701) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((23351 : Rat) / 549755813888) = N3.frac (23351) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 47 (pt 0)).hi = ((23351 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 47 (pt 0)).hi = N3.frac (23351) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS47.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS47.c1) - q11LiteralEndpointPi082FS47.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS47.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS47.s1) - q11LiteralEndpointPi082FS47.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (47 : Nat) + 1 = 48 := by decide +kernel
  have hBridge41 : (48 : Rat) = N3.frac (48) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (48 : Int)
  have hBridge42 : (((47 : Nat) : Rat) + 1) = (48 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((47 : Nat) : Rat) + 1) = N3.frac (48) 1 := hBridge42.trans hBridge41
  have hInteger44 : (48 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS47.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (46701 : Int) * 1099511627776 = (46701 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo) = N3.frac (46701) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352181241617 : Int) * 1099511627776 + (46701 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387227318894187895586816 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS47.v.lo + (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo)) = N3.frac (-387227318894187895586816) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352181194916 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387227318894187895586816 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387227318894187895586816 : Int) * 1099511627776 < ((-352181194916 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS47.v.lo + (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo))) = N3.frac (-352181194916) 1099511627776 := FourierCross.rdnCert (-352181194916 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (23351 : Int) * 549755813888 = (23351 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi) = N3.frac (23351) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-176090620783 : Int) * 549755813888 + (23351 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (-96806829709253322735616 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS47.v.hi + (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi)) = N3.frac (-96806829709253322735616) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352181194864 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96806829709253322735616 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger67 : (-96806829709253322735616 : Int) * 1099511627776 ≤ (-352181194864 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS47.v.hi + (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi))) = N3.frac (-352181194864) 1099511627776 := FourierCross.rupCert (-352181194864 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (46701 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS47.d.lo + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS47.d.lo + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (23351 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS47.d.hi + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS47.d.hi + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS47.c1 = q11LiteralEndpointPi082FS48.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS47.c1) - q11LiteralEndpointPi082FS47.c0) = q11LiteralEndpointPi082FS48.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS47.s1 = q11LiteralEndpointPi082FS48.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS47.s1) - q11LiteralEndpointPi082FS47.s0) = q11LiteralEndpointPi082FS48.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-352181194916 : Int) * 274877906944 = (-88045298729 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS47.v.lo + (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).lo))) = q11LiteralEndpointPi082FS48.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger94 hInteger95
  have hInteger97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger98 : (-352181194864 : Int) * 68719476736 = (-22011324679 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS47.v.hi + (q11LiteralEndpointPi082FS47.c1 * (q11BTab.getD 47 (pt 0)).hi))) = q11LiteralEndpointPi082FS48.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger97 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS47.d.lo + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).lo))) = q11LiteralEndpointPi082FS48.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS47.d.hi + (((((47 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS47.s1) * (q11BTab.getD 47 (pt 0)).hi))) = q11LiteralEndpointPi082FS48.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge99, hBridge101, hBridge102⟩

end Li2Lean.P0.Q11Data
end
