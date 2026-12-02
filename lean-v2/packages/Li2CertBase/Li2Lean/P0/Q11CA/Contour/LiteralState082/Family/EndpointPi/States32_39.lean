/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States24_31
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
def q11LiteralEndpointPi082FS32 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352134491707 : Rat) / 1099511627776), ((-44016811459 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS32_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 32 = q11LiteralEndpointPi082FS32 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 31 q11LiteralEndpointPi082FS31 q11LiteralEndpointPi082FS32
    q11LiteralEndpointPi082FS31_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS32.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS32.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS32.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS32.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS32.v.lo = N3.frac (-352134491707) 1099511627776 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS32.v.hi = N3.frac (-44016811459) 137438953472 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS32.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS32.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS31.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS31.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS31.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS31.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS31.v.lo = N3.frac (-176067245853) 549755813888 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS31.v.hi = N3.frac (-352134491673) 1099511627776 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS31.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS31.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-1 : Rat) / 1099511627776) = N3.frac (-1) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 31 (pt 0)).lo = ((-1 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 31 (pt 0)).lo = N3.frac (-1) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((1 : Rat) / 1099511627776) = N3.frac (1) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 31 (pt 0)).hi = ((1 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 31 (pt 0)).hi = N3.frac (1) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS31.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS31.c1) - q11LiteralEndpointPi082FS31.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS31.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS31.s1) - q11LiteralEndpointPi082FS31.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (31 : Nat) + 1 = 32 := by decide +kernel
  have hBridge41 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (32 : Int)
  have hBridge42 : (((31 : Nat) : Rat) + 1) = (32 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((31 : Nat) : Rat) + 1) = N3.frac (32) 1 := hBridge42.trans hBridge41
  have hInteger44 : (32 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS31.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-1 : Int) * 1099511627776 = (-1 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo) = N3.frac (-1) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-176067245853 : Int) * 1099511627776 + (-1 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193587984086418971426816 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS31.v.lo + (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo)) = N3.frac (-193587984086418971426816) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352134491707 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193587984086418971426816 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193587984086418971426816 : Int) * 1099511627776 < ((-352134491707 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS31.v.lo + (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo))) = N3.frac (-352134491707) 1099511627776 := FourierCross.rdnCert (-352134491707 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (1 : Int) * 1099511627776 = (1 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi) = N3.frac (1) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352134491673 : Int) * 1099511627776 + (1 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387175968134355035881472 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS31.v.hi + (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi)) = N3.frac (-387175968134355035881472) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger49 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352134491672 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387175968134355035881472 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387175968134355035881472 : Int) * 1099511627776 ≤ (-352134491672 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS31.v.hi + (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi))) = N3.frac (-352134491672) 1099511627776 := FourierCross.rupCert (-352134491672 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-1 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS31.d.lo + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS31.d.lo + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (1 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hBridge81 : (q11LiteralEndpointPi082FS31.d.hi + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger82 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpointPi082FS31.d.hi + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger75 hBridge81 hInteger82 hInteger76
  have hInteger84 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpointPi082FS31.c1 = q11LiteralEndpointPi082FS32.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger86 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge87 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS31.c1) - q11LiteralEndpointPi082FS31.c0) = q11LiteralEndpointPi082FS32.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger88 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS31.s1 = q11LiteralEndpointPi082FS32.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger88
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS31.s1) - q11LiteralEndpointPi082FS31.s0) = q11LiteralEndpointPi082FS32.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger91 : (-352134491707 : Int) * 1099511627776 = (-352134491707 : Int) * 1099511627776 := by decide +kernel
  have hBridge92 : (rdn (q11LiteralEndpointPi082FS31.v.lo + (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo))) = q11LiteralEndpointPi082FS32.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger91
  have hInteger93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger94 : (-352134491672 : Int) * 137438953472 = (-44016811459 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS31.v.hi + (q11LiteralEndpointPi082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi))) = q11LiteralEndpointPi082FS32.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger93 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS31.d.lo + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo))) = q11LiteralEndpointPi082FS32.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS31.d.hi + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi))) = q11LiteralEndpointPi082FS32.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger49 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge85, hBridge87, hBridge89, hBridge90, hBridge92, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpointPi082FS33 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-5504506817 : Rat) / 17179869184), ((-88072109063 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS33_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 33 = q11LiteralEndpointPi082FS33 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 32 q11LiteralEndpointPi082FS32 q11LiteralEndpointPi082FS33
    q11LiteralEndpointPi082FS32_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS33.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS33.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS33.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS33.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS33.v.lo = N3.frac (-5504506817) 17179869184 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS33.v.hi = N3.frac (-88072109063) 274877906944 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS33.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS33.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS32.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS32.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS32.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS32.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS32.v.lo = N3.frac (-352134491707) 1099511627776 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS32.v.hi = N3.frac (-44016811459) 137438953472 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS32.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS32.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((38486145 : Rat) / 274877906944) = N3.frac (38486145) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 32 (pt 0)).lo = ((38486145 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 32 (pt 0)).lo = N3.frac (38486145) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((153944581 : Rat) / 1099511627776) = N3.frac (153944581) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 32 (pt 0)).hi = ((153944581 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 32 (pt 0)).hi = N3.frac (153944581) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS32.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS32.c1) - q11LiteralEndpointPi082FS32.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS32.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS32.s1) - q11LiteralEndpointPi082FS32.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (32 : Nat) + 1 = 33 := by decide +kernel
  have hBridge41 : (33 : Rat) = N3.frac (33) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (33 : Int)
  have hBridge42 : (((32 : Nat) : Rat) + 1) = (33 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((32 : Nat) : Rat) + 1) = N3.frac (33) 1 := hBridge42.trans hBridge41
  have hInteger44 : (33 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS32.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (153944581 : Int) * 1099511627776 = (-153944581 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi) = N3.frac (-153944581) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352134491707 : Int) * 1099511627776 + (-153944581 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387345232029680547135488 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS32.v.lo + (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi)) = N3.frac (-387345232029680547135488) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352288436288 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387345232029680547135488 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387345232029680547135488 : Int) * 1099511627776 < ((-352288436288 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS32.v.lo + (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi))) = N3.frac (-352288436288) 1099511627776 := FourierCross.rdnCert (-352288436288 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (38486145 : Int) * 274877906944 = (-38486145 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo) = N3.frac (-38486145) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 75 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-44016811459 : Int) * 274877906944 + (-38486145 : Int) * 137438953472) * ((1 * 2 ^ 75 : Nat) : Int) = (-12104538499690566516736 : Int) * 137438953472 * 274877906944 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS32.v.hi + (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo)) = N3.frac (-12104538499690566516736) ((1 * 2 ^ 75 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger59 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 75) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352288436252 : Int) - 1) * ((1 * 2 ^ 75 : Nat) : Int) < (-12104538499690566516736 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37778931862957161709567 rfl
  have hInteger68 : (-12104538499690566516736 : Int) * 1099511627776 ≤ (-352288436252 : Int) * ((1 * 2 ^ 75 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS32.v.hi + (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo))) = N3.frac (-352288436252) 1099511627776 := FourierCross.rupCert (-352288436252 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (38486145 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge73 : (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger72)
  have hInteger74 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS32.d.lo + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger74)
  have hInteger76 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS32.d.lo + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (153944581 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS32.d.hi + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS32.d.hi + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS32.c1 = q11LiteralEndpointPi082FS33.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS32.c1) - q11LiteralEndpointPi082FS32.c0) = q11LiteralEndpointPi082FS33.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS32.s1 = q11LiteralEndpointPi082FS33.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS32.s1) - q11LiteralEndpointPi082FS32.s0) = q11LiteralEndpointPi082FS33.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInteger96 : (-352288436288 : Int) * 17179869184 = (-5504506817 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS32.v.lo + (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi))) = q11LiteralEndpointPi082FS33.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger95 hInteger96
  have hInteger98 : (-352288436252 : Int) * 274877906944 = (-88072109063 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS32.v.hi + (q11LiteralEndpointPi082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo))) = q11LiteralEndpointPi082FS33.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger59 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS32.d.lo + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo))) = q11LiteralEndpointPi082FS33.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS32.d.hi + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi))) = q11LiteralEndpointPi082FS33.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge97, hBridge99, hBridge101, hBridge102⟩
def q11LiteralEndpointPi082FS34 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-44010780853 : Rat) / 137438953472), ((-352086246787 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS34_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 34 = q11LiteralEndpointPi082FS34 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 33 q11LiteralEndpointPi082FS33 q11LiteralEndpointPi082FS34
    q11LiteralEndpointPi082FS33_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS34.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS34.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS34.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS34.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS34.v.lo = N3.frac (-44010780853) 137438953472 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS34.v.hi = N3.frac (-352086246787) 1099511627776 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS34.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS34.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS33.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS33.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS33.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS33.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS33.v.lo = N3.frac (-5504506817) 17179869184 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS33.v.hi = N3.frac (-88072109063) 274877906944 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS33.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS33.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((25273683 : Rat) / 137438953472) = N3.frac (25273683) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 33 (pt 0)).lo = ((25273683 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 33 (pt 0)).lo = N3.frac (25273683) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((202189465 : Rat) / 1099511627776) = N3.frac (202189465) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 33 (pt 0)).hi = ((202189465 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 33 (pt 0)).hi = N3.frac (202189465) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS33.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS33.c1) - q11LiteralEndpointPi082FS33.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS33.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS33.s1) - q11LiteralEndpointPi082FS33.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (33 : Nat) + 1 = 34 := by decide +kernel
  have hBridge41 : (34 : Rat) = N3.frac (34) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (34 : Int)
  have hBridge42 : (((33 : Nat) : Rat) + 1) = (34 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((33 : Nat) : Rat) + 1) = N3.frac (34) 1 := hBridge42.trans hBridge41
  have hInteger44 : (34 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS33.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (25273683 : Int) * 137438953472 = (25273683 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo) = N3.frac (25273683) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 71 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 71 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-5504506817 : Int) * 137438953472 + (25273683 : Int) * 17179869184) * ((1 * 2 ^ 71 : Nat) : Int) = (-756099457740231933952 : Int) * 17179869184 * 137438953472 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS33.v.lo + (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo)) = N3.frac (-756099457740231933952) ((1 * 2 ^ 71 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 71) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 71 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352086246824 : Int) * ((1 * 2 ^ 71 : Nat) : Int) ≤ (-756099457740231933952 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-756099457740231933952 : Int) * 1099511627776 < ((-352086246824 : Int) + 1) * ((1 * 2 ^ 71 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2361183241434822606847 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS33.v.lo + (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo))) = N3.frac (-352086246824) 1099511627776 := FourierCross.rdnCert (-352086246824 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (202189465 : Int) * 1099511627776 = (202189465 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi) = N3.frac (202189465) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger64 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((-88072109063 : Int) * 1099511627776 + (202189465 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (-96780730580579204988928 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge66 : (q11LiteralEndpointPi082FS33.v.hi + (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi)) = N3.frac (-96780730580579204988928) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger63 hInteger60 hInteger64 hInteger65)
  have hInteger67 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger68 : ((-352086246787 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96780730580579204988928 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger69 : (-96780730580579204988928 : Int) * 1099511627776 ≤ (-352086246787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge70 : (rup (q11LiteralEndpointPi082FS33.v.hi + (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi))) = N3.frac (-352086246787) 1099511627776 := FourierCross.rupCert (-352086246787 : Int) hInteger67 hBridge66 hInteger68 hInteger69
  have hInteger71 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge72 : (0 : Rat) ≤ ((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger71
  have hInteger73 : (0 : Int) * (25273683 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge74 : (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge76 : (q11LiteralEndpointPi082FS33.d.lo + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge74).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger75)
  have hInteger77 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger78 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger79 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge80 : (rdn (q11LiteralEndpointPi082FS33.d.lo + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger77 hBridge76 hInteger78 hInteger79
  have hInteger81 : (0 : Int) * (202189465 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger81)
  have hInteger83 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge84 : (q11LiteralEndpointPi082FS33.d.hi + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge82).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger83)
  have hInteger85 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger86 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger87 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge88 : (rup (q11LiteralEndpointPi082FS33.d.hi + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger85 hBridge84 hInteger86 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS33.c1 = q11LiteralEndpointPi082FS34.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS33.c1) - q11LiteralEndpointPi082FS33.c0) = q11LiteralEndpointPi082FS34.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger93 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge94 : q11LiteralEndpointPi082FS33.s1 = q11LiteralEndpointPi082FS34.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger93
  have hBridge95 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS33.s1) - q11LiteralEndpointPi082FS33.s0) = q11LiteralEndpointPi082FS34.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger93
  have hInteger96 : (-352086246824 : Int) * 137438953472 = (-44010780853 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS33.v.lo + (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo))) = q11LiteralEndpointPi082FS34.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger60 hInteger49 hInteger96
  have hInteger98 : (-352086246787 : Int) * 1099511627776 = (-352086246787 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS33.v.hi + (q11LiteralEndpointPi082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi))) = q11LiteralEndpointPi082FS34.v.hi := by simpa only [hBridge70, hBridge6] using N3.eq hInteger60 hInteger60 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS33.d.lo + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo))) = q11LiteralEndpointPi082FS34.d.lo := by simpa only [hBridge80, hBridge7] using N3.eq hInteger60 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS33.d.hi + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi))) = q11LiteralEndpointPi082FS34.d.hi := by simpa only [hBridge88, hBridge8] using N3.eq hInteger60 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge72]
  exact ⟨hBridge90, hBridge92, hBridge94, hBridge95, hBridge97, hBridge99, hBridge101, hBridge102⟩
def q11LiteralEndpointPi082FS35 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352224035957 : Rat) / 1099511627776), ((-352224035919 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS35_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 35 = q11LiteralEndpointPi082FS35 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 34 q11LiteralEndpointPi082FS34 q11LiteralEndpointPi082FS35
    q11LiteralEndpointPi082FS34_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS35.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS35.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS35.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS35.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS35.v.lo = N3.frac (-352224035957) 1099511627776 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS35.v.hi = N3.frac (-352224035919) 1099511627776 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS35.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS35.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS34.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS34.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS34.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS34.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS34.v.lo = N3.frac (-44010780853) 137438953472 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS34.v.hi = N3.frac (-352086246787) 1099511627776 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS34.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS34.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((34447283 : Rat) / 274877906944) = N3.frac (34447283) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 34 (pt 0)).lo = ((34447283 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 34 (pt 0)).lo = N3.frac (34447283) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((137789133 : Rat) / 1099511627776) = N3.frac (137789133) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 34 (pt 0)).hi = ((137789133 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 34 (pt 0)).hi = N3.frac (137789133) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS34.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS34.c1) - q11LiteralEndpointPi082FS34.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS34.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS34.s1) - q11LiteralEndpointPi082FS34.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (34 : Nat) + 1 = 35 := by decide +kernel
  have hBridge41 : (35 : Rat) = N3.frac (35) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (35 : Int)
  have hBridge42 : (((34 : Nat) : Rat) + 1) = (35 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((34 : Nat) : Rat) + 1) = N3.frac (35) 1 := hBridge42.trans hBridge41
  have hInteger44 : (35 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS34.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (137789133 : Int) * 1099511627776 = (-137789133 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi) = N3.frac (-137789133) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-44010780853 : Int) * 1099511627776 + (-137789133 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (-48409302889614177992704 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS34.v.lo + (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi)) = N3.frac (-48409302889614177992704) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352224035957 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48409302889614177992704 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48409302889614177992704 : Int) * 1099511627776 < ((-352224035957 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS34.v.lo + (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi))) = N3.frac (-352224035957) 1099511627776 := FourierCross.rdnCert (-352224035957 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (-1 : Int) * (34447283 : Int) * 274877906944 = (-34447283 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo) = N3.frac (-34447283) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-352086246787 : Int) * 274877906944 + (-34447283 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (-96818605768782995521536 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS34.v.hi + (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo)) = N3.frac (-96818605768782995521536) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352224035919 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96818605768782995521536 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger68 : (-96818605768782995521536 : Int) * 1099511627776 ≤ (-352224035919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS34.v.hi + (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo))) = N3.frac (-352224035919) 1099511627776 := FourierCross.rupCert (-352224035919 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (34447283 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge73 : (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger72)
  have hInteger74 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS34.d.lo + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger74)
  have hInteger76 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS34.d.lo + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (137789133 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS34.d.hi + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS34.d.hi + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS34.c1 = q11LiteralEndpointPi082FS35.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS34.c1) - q11LiteralEndpointPi082FS34.c0) = q11LiteralEndpointPi082FS35.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS34.s1 = q11LiteralEndpointPi082FS35.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS34.s1) - q11LiteralEndpointPi082FS34.s0) = q11LiteralEndpointPi082FS35.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352224035957 : Int) * 1099511627776 = (-352224035957 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS34.v.lo + (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi))) = q11LiteralEndpointPi082FS35.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger95
  have hInteger97 : (-352224035919 : Int) * 1099511627776 = (-352224035919 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS34.v.hi + (q11LiteralEndpointPi082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo))) = q11LiteralEndpointPi082FS35.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS34.d.lo + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo))) = q11LiteralEndpointPi082FS35.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS34.d.hi + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi))) = q11LiteralEndpointPi082FS35.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS36 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352209330077 : Rat) / 1099511627776), ((-176104665019 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS36_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 36 = q11LiteralEndpointPi082FS36 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 35 q11LiteralEndpointPi082FS35 q11LiteralEndpointPi082FS36
    q11LiteralEndpointPi082FS35_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS36.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS36.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS36.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS36.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS36.v.lo = N3.frac (-352209330077) 1099511627776 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS36.v.hi = N3.frac (-176104665019) 549755813888 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS36.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS36.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS35.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS35.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS35.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS35.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS35.v.lo = N3.frac (-352224035957) 1099511627776 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS35.v.hi = N3.frac (-352224035919) 1099511627776 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS35.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS35.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((1838235 : Rat) / 137438953472) = N3.frac (1838235) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 35 (pt 0)).lo = ((1838235 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 35 (pt 0)).lo = N3.frac (1838235) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((14705881 : Rat) / 1099511627776) = N3.frac (14705881) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 35 (pt 0)).hi = ((14705881 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 35 (pt 0)).hi = N3.frac (14705881) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS35.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS35.c1) - q11LiteralEndpointPi082FS35.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS35.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS35.s1) - q11LiteralEndpointPi082FS35.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (35 : Nat) + 1 = 36 := by decide +kernel
  have hBridge41 : (36 : Rat) = N3.frac (36) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (36 : Int)
  have hBridge42 : (((35 : Nat) : Rat) + 1) = (36 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((35 : Nat) : Rat) + 1) = N3.frac (36) 1 := hBridge42.trans hBridge41
  have hInteger44 : (36 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS35.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (1838235 : Int) * 137438953472 = (1838235 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo) = N3.frac (1838235) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352224035957 : Int) * 137438953472 + (1838235 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (-48407281728857093177344 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS35.v.lo + (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo)) = N3.frac (-48407281728857093177344) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352209330077 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48407281728857093177344 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48407281728857093177344 : Int) * 1099511627776 < ((-352209330077 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS35.v.lo + (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo))) = N3.frac (-352209330077) 1099511627776 := FourierCross.rdnCert (-352209330077 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (14705881 : Int) * 1099511627776 = (14705881 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi) = N3.frac (14705881) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352224035919 : Int) * 1099511627776 + (14705881 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387258253787975791935488 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS35.v.hi + (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi)) = N3.frac (-387258253787975791935488) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352209330038 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387258253787975791935488 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387258253787975791935488 : Int) * 1099511627776 ≤ (-352209330038 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS35.v.hi + (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi))) = N3.frac (-352209330038) 1099511627776 := FourierCross.rupCert (-352209330038 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (1838235 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge72 : (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS35.d.lo + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS35.d.lo + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (14705881 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS35.d.hi + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS35.d.hi + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS35.c1 = q11LiteralEndpointPi082FS36.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS35.c1) - q11LiteralEndpointPi082FS35.c0) = q11LiteralEndpointPi082FS36.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS35.s1 = q11LiteralEndpointPi082FS36.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS35.s1) - q11LiteralEndpointPi082FS35.s0) = q11LiteralEndpointPi082FS36.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352209330077 : Int) * 1099511627776 = (-352209330077 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS35.v.lo + (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo))) = q11LiteralEndpointPi082FS36.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-352209330038 : Int) * 549755813888 = (-176104665019 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS35.v.hi + (q11LiteralEndpointPi082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi))) = q11LiteralEndpointPi082FS36.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS35.d.lo + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo))) = q11LiteralEndpointPi082FS36.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS35.d.hi + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi))) = q11LiteralEndpointPi082FS36.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS37 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352117970119 : Rat) / 1099511627776), ((-352117970079 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS37_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 37 = q11LiteralEndpointPi082FS37 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 36 q11LiteralEndpointPi082FS36 q11LiteralEndpointPi082FS37
    q11LiteralEndpointPi082FS36_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS37.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS37.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS37.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS37.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS37.v.lo = N3.frac (-352117970119) 1099511627776 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS37.v.hi = N3.frac (-352117970079) 1099511627776 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS37.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS37.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS36.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS36.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS36.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS36.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS36.v.lo = N3.frac (-352209330077) 1099511627776 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS36.v.hi = N3.frac (-176104665019) 549755813888 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS36.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS36.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-91359959 : Rat) / 1099511627776) = N3.frac (-91359959) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 36 (pt 0)).lo = ((-91359959 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 36 (pt 0)).lo = N3.frac (-91359959) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-45679979 : Rat) / 549755813888) = N3.frac (-45679979) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 36 (pt 0)).hi = ((-45679979 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 36 (pt 0)).hi = N3.frac (-45679979) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS36.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS36.c1) - q11LiteralEndpointPi082FS36.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS36.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS36.s1) - q11LiteralEndpointPi082FS36.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (36 : Nat) + 1 = 37 := by decide +kernel
  have hBridge41 : (37 : Rat) = N3.frac (37) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (37 : Int)
  have hBridge42 : (((36 : Nat) : Rat) + 1) = (37 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((36 : Nat) : Rat) + 1) = N3.frac (37) 1 := hBridge42.trans hBridge41
  have hInteger44 : (37 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS36.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-45679979 : Int) * 549755813888 = (45679979 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi) = N3.frac (45679979) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352209330077 : Int) * 549755813888 + (45679979 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193578901247361309212672 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS36.v.lo + (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi)) = N3.frac (-193578901247361309212672) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352117970119 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193578901247361309212672 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193578901247361309212672 : Int) * 1099511627776 < ((-352117970119 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS36.v.lo + (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi))) = N3.frac (-352117970119) 1099511627776 := FourierCross.rdnCert (-352117970119 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (-91359959 : Int) * 1099511627776 = (91359959 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo) = N3.frac (91359959) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : ((-176104665019 : Int) * 1099511627776 + (91359959 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193578901225371076657152 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpointPi082FS36.v.hi + (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo)) = N3.frac (-193578901225371076657152) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger52 hInteger53 hInteger62)
  have hInteger64 : ((-352117970079 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193578901225371076657152 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger65 : (-193578901225371076657152 : Int) * 1099511627776 ≤ (-352117970079 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge66 : (rup (q11LiteralEndpointPi082FS36.v.hi + (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo))) = N3.frac (-352117970079) 1099511627776 := FourierCross.rupCert (-352117970079 : Int) hInteger56 hBridge63 hInteger64 hInteger65
  have hInteger67 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge68 : (0 : Rat) ≤ ((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger67
  have hInteger69 : (0 : Int) * (-91359959 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge70 : (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger69)
  have hInteger71 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11LiteralEndpointPi082FS36.d.lo + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge70).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge76 : (rdn (q11LiteralEndpointPi082FS36.d.lo + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger73 hBridge72 hInteger74 hInteger75
  have hInteger77 : (0 : Int) * (-45679979 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge78 : (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger77)
  have hInteger79 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (q11LiteralEndpointPi082FS36.d.hi + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge78).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger82 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger83 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge84 : (rup (q11LiteralEndpointPi082FS36.d.hi + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger81 hBridge80 hInteger82 hInteger83
  have hInteger85 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge86 : q11LiteralEndpointPi082FS36.c1 = q11LiteralEndpointPi082FS37.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS36.c1) - q11LiteralEndpointPi082FS36.c0) = q11LiteralEndpointPi082FS37.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpointPi082FS36.s1 = q11LiteralEndpointPi082FS37.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS36.s1) - q11LiteralEndpointPi082FS36.s0) = q11LiteralEndpointPi082FS37.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (-352117970119 : Int) * 1099511627776 = (-352117970119 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpointPi082FS36.v.lo + (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi))) = q11LiteralEndpointPi082FS37.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger92
  have hInteger94 : (-352117970079 : Int) * 1099511627776 = (-352117970079 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS36.v.hi + (q11LiteralEndpointPi082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo))) = q11LiteralEndpointPi082FS37.v.hi := by simpa only [hBridge66, hBridge6] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS36.d.lo + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo))) = q11LiteralEndpointPi082FS37.d.lo := by simpa only [hBridge76, hBridge7] using N3.eq hInteger52 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS36.d.hi + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi))) = q11LiteralEndpointPi082FS37.d.hi := by simpa only [hBridge84, hBridge8] using N3.eq hInteger52 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge68]
  exact ⟨hBridge86, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpointPi082FS38 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352245618629 : Rat) / 1099511627776), ((-88061404647 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS38_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 38 = q11LiteralEndpointPi082FS38 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 37 q11LiteralEndpointPi082FS37 q11LiteralEndpointPi082FS38
    q11LiteralEndpointPi082FS37_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS38.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS38.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS38.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS38.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS38.v.lo = N3.frac (-352245618629) 1099511627776 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS38.v.hi = N3.frac (-88061404647) 274877906944 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS38.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS38.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS37.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS37.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS37.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS37.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS37.v.lo = N3.frac (-352117970119) 1099511627776 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS37.v.hi = N3.frac (-352117970079) 1099511627776 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS37.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS37.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-63824255 : Rat) / 549755813888) = N3.frac (-63824255) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 37 (pt 0)).lo = ((-63824255 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 37 (pt 0)).lo = N3.frac (-63824255) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-127648509 : Rat) / 1099511627776) = N3.frac (-127648509) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 37 (pt 0)).hi = ((-127648509 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 37 (pt 0)).hi = N3.frac (-127648509) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS37.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS37.c1) - q11LiteralEndpointPi082FS37.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS37.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS37.s1) - q11LiteralEndpointPi082FS37.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (37 : Nat) + 1 = 38 := by decide +kernel
  have hBridge41 : (38 : Rat) = N3.frac (38) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (38 : Int)
  have hBridge42 : (((37 : Nat) : Rat) + 1) = (38 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((37 : Nat) : Rat) + 1) = N3.frac (38) 1 := hBridge42.trans hBridge41
  have hInteger44 : (38 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS37.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-63824255 : Int) * 549755813888 = (-63824255 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo) = N3.frac (-63824255) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352117970119 : Int) * 549755813888 + (-63824255 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193649076757867949719552 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS37.v.lo + (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo)) = N3.frac (-193649076757867949719552) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352245618629 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193649076757867949719552 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193649076757867949719552 : Int) * 1099511627776 < ((-352245618629 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS37.v.lo + (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo))) = N3.frac (-352245618629) 1099511627776 := FourierCross.rdnCert (-352245618629 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (-127648509 : Int) * 1099511627776 = (-127648509 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi) = N3.frac (-127648509) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352117970079 : Int) * 1099511627776 + (-127648509 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387298153470655922700288 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS37.v.hi + (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi)) = N3.frac (-387298153470655922700288) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352245618588 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387298153470655922700288 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387298153470655922700288 : Int) * 1099511627776 ≤ (-352245618588 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS37.v.hi + (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi))) = N3.frac (-352245618588) 1099511627776 := FourierCross.rupCert (-352245618588 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-63824255 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS37.d.lo + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS37.d.lo + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-127648509 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS37.d.hi + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS37.d.hi + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS37.c1 = q11LiteralEndpointPi082FS38.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS37.c1) - q11LiteralEndpointPi082FS37.c0) = q11LiteralEndpointPi082FS38.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS37.s1 = q11LiteralEndpointPi082FS38.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS37.s1) - q11LiteralEndpointPi082FS37.s0) = q11LiteralEndpointPi082FS38.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352245618629 : Int) * 1099511627776 = (-352245618629 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS37.v.lo + (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo))) = q11LiteralEndpointPi082FS38.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-352245618588 : Int) * 274877906944 = (-88061404647 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS37.v.hi + (q11LiteralEndpointPi082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi))) = q11LiteralEndpointPi082FS38.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS37.d.lo + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo))) = q11LiteralEndpointPi082FS38.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS37.d.hi + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi))) = q11LiteralEndpointPi082FS38.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS39 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352156536869 : Rat) / 1099511627776), ((-352156536827 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS39_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 39 = q11LiteralEndpointPi082FS39 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 38 q11LiteralEndpointPi082FS38 q11LiteralEndpointPi082FS39
    q11LiteralEndpointPi082FS38_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS39.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS39.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS39.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS39.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS39.v.lo = N3.frac (-352156536869) 1099511627776 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS39.v.hi = N3.frac (-352156536827) 1099511627776 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS39.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS39.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS38.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS38.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS38.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS38.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS38.v.lo = N3.frac (-352245618629) 1099511627776 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS38.v.hi = N3.frac (-88061404647) 274877906944 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS38.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS38.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-89081761 : Rat) / 1099511627776) = N3.frac (-89081761) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 38 (pt 0)).lo = ((-89081761 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 38 (pt 0)).lo = N3.frac (-89081761) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-2783805 : Rat) / 34359738368) = N3.frac (-2783805) 34359738368 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 38 (pt 0)).hi = ((-2783805 : Rat) / 34359738368) := by rfl
  have hBridge27 : (q11BTab.getD 38 (pt 0)).hi = N3.frac (-2783805) 34359738368 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS38.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS38.c1) - q11LiteralEndpointPi082FS38.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS38.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS38.s1) - q11LiteralEndpointPi082FS38.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (38 : Nat) + 1 = 39 := by decide +kernel
  have hBridge41 : (39 : Rat) = N3.frac (39) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (39 : Int)
  have hBridge42 : (((38 : Nat) : Rat) + 1) = (39 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((38 : Nat) : Rat) + 1) = N3.frac (39) 1 := hBridge42.trans hBridge41
  have hInteger44 : (39 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS38.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-2783805 : Int) * 34359738368 = (2783805 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi) = N3.frac (2783805) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 75 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352245618629 : Int) * 34359738368 + (2783805 : Int) * 1099511627776) * ((1 * 2 ^ 75 : Nat) : Int) = (-12100006471399785889792 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS38.v.lo + (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi)) = N3.frac (-12100006471399785889792) ((1 * 2 ^ 75 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 75) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352156536869 : Int) * ((1 * 2 ^ 75 : Nat) : Int) ≤ (-12100006471399785889792 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-12100006471399785889792 : Int) * 1099511627776 < ((-352156536869 : Int) + 1) * ((1 * 2 ^ 75 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37778931862957161709567 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS38.v.lo + (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi))) = N3.frac (-352156536869) 1099511627776 := FourierCross.rdnCert (-352156536869 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (-89081761 : Int) * 1099511627776 = (89081761 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo) = N3.frac (89081761) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-88061404647 : Int) * 1099511627776 + (89081761 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (-96800051759653415026688 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS38.v.hi + (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo)) = N3.frac (-96800051759653415026688) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger52 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352156536827 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96800051759653415026688 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger68 : (-96800051759653415026688 : Int) * 1099511627776 ≤ (-352156536827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS38.v.hi + (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo))) = N3.frac (-352156536827) 1099511627776 := FourierCross.rupCert (-352156536827 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-89081761 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS38.d.lo + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS38.d.lo + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-2783805 : Int) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge81 : (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 34359738368 + (0 : Int) * 1) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS38.d.hi + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi)) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (34359738368 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 34359738368 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 34359738368 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS38.d.hi + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS38.c1 = q11LiteralEndpointPi082FS39.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS38.c1) - q11LiteralEndpointPi082FS38.c0) = q11LiteralEndpointPi082FS39.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS38.s1 = q11LiteralEndpointPi082FS39.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS38.s1) - q11LiteralEndpointPi082FS38.s0) = q11LiteralEndpointPi082FS39.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352156536869 : Int) * 1099511627776 = (-352156536869 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS38.v.lo + (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi))) = q11LiteralEndpointPi082FS39.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger95
  have hInteger97 : (-352156536827 : Int) * 1099511627776 = (-352156536827 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS38.v.hi + (q11LiteralEndpointPi082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo))) = q11LiteralEndpointPi082FS39.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger52 hInteger52 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS38.d.lo + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo))) = q11LiteralEndpointPi082FS39.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS38.d.hi + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi))) = q11LiteralEndpointPi082FS39.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩

end Li2Lean.P0.Q11Data
end
