/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States32_39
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
def q11LiteralEndpointPi082FS40 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352168947479 : Rat) / 1099511627776), ((-88042236859 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS40_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 40 = q11LiteralEndpointPi082FS40 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 39 q11LiteralEndpointPi082FS39 q11LiteralEndpointPi082FS40
    q11LiteralEndpointPi082FS39_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS40.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS40.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS40.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS40.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS40.v.lo = N3.frac (-352168947479) 1099511627776 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS40.v.hi = N3.frac (-88042236859) 274877906944 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS40.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS40.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS39.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS39.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS39.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS39.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS39.v.lo = N3.frac (-352156536869) 1099511627776 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS39.v.hi = N3.frac (-352156536827) 1099511627776 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS39.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS39.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-6205305 : Rat) / 549755813888) = N3.frac (-6205305) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 39 (pt 0)).lo = ((-6205305 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 39 (pt 0)).lo = N3.frac (-6205305) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-12410609 : Rat) / 1099511627776) = N3.frac (-12410609) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 39 (pt 0)).hi = ((-12410609 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 39 (pt 0)).hi = N3.frac (-12410609) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS39.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS39.c1) - q11LiteralEndpointPi082FS39.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS39.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS39.s1) - q11LiteralEndpointPi082FS39.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (39 : Nat) + 1 = 40 := by decide +kernel
  have hBridge41 : (40 : Rat) = N3.frac (40) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (40 : Int)
  have hBridge42 : (((39 : Nat) : Rat) + 1) = (40 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((39 : Nat) : Rat) + 1) = N3.frac (40) 1 := hBridge42.trans hBridge41
  have hInteger44 : (40 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS39.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-6205305 : Int) * 549755813888 = (-6205305 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo) = N3.frac (-6205305) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352156536869 : Int) * 549755813888 + (-6205305 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193606926347397970788352 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS39.v.lo + (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo)) = N3.frac (-193606926347397970788352) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352168947479 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193606926347397970788352 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193606926347397970788352 : Int) * 1099511627776 < ((-352168947479 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS39.v.lo + (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo))) = N3.frac (-352168947479) 1099511627776 := FourierCross.rdnCert (-352168947479 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (-12410609 : Int) * 1099511627776 = (-12410609 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi) = N3.frac (-12410609) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352156536827 : Int) * 1099511627776 + (-12410609 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387213852647516941582336 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS39.v.hi + (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi)) = N3.frac (-387213852647516941582336) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352168947436 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387213852647516941582336 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387213852647516941582336 : Int) * 1099511627776 ≤ (-352168947436 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS39.v.hi + (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi))) = N3.frac (-352168947436) 1099511627776 := FourierCross.rupCert (-352168947436 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-6205305 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS39.d.lo + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS39.d.lo + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-12410609 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS39.d.hi + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS39.d.hi + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS39.c1 = q11LiteralEndpointPi082FS40.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS39.c1) - q11LiteralEndpointPi082FS39.c0) = q11LiteralEndpointPi082FS40.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS39.s1 = q11LiteralEndpointPi082FS40.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS39.s1) - q11LiteralEndpointPi082FS39.s0) = q11LiteralEndpointPi082FS40.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352168947479 : Int) * 1099511627776 = (-352168947479 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS39.v.lo + (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo))) = q11LiteralEndpointPi082FS40.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-352168947436 : Int) * 274877906944 = (-88042236859 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS39.v.hi + (q11LiteralEndpointPi082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi))) = q11LiteralEndpointPi082FS40.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS39.d.lo + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo))) = q11LiteralEndpointPi082FS40.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS39.d.hi + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi))) = q11LiteralEndpointPi082FS40.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS41 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352221079757 : Rat) / 1099511627776), ((-352221079713 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS41_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 41 = q11LiteralEndpointPi082FS41 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 40 q11LiteralEndpointPi082FS40 q11LiteralEndpointPi082FS41
    q11LiteralEndpointPi082FS40_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS41.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS41.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS41.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS41.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS41.v.lo = N3.frac (-352221079757) 1099511627776 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS41.v.hi = N3.frac (-352221079713) 1099511627776 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS41.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS41.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS40.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS40.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS40.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS40.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS40.v.lo = N3.frac (-352168947479) 1099511627776 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS40.v.hi = N3.frac (-88042236859) 274877906944 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS40.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS40.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((52132277 : Rat) / 1099511627776) = N3.frac (52132277) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 40 (pt 0)).lo = ((52132277 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 40 (pt 0)).lo = N3.frac (52132277) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((26066139 : Rat) / 549755813888) = N3.frac (26066139) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 40 (pt 0)).hi = ((26066139 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 40 (pt 0)).hi = N3.frac (26066139) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS40.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS40.c1) - q11LiteralEndpointPi082FS40.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS40.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS40.s1) - q11LiteralEndpointPi082FS40.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (40 : Nat) + 1 = 41 := by decide +kernel
  have hBridge41 : (41 : Rat) = N3.frac (41) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (41 : Int)
  have hBridge42 : (((40 : Nat) : Rat) + 1) = (41 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((40 : Nat) : Rat) + 1) = N3.frac (41) 1 := hBridge42.trans hBridge41
  have hInteger44 : (41 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS40.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (26066139 : Int) * 549755813888 = (-26066139 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi) = N3.frac (-26066139) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352168947479 : Int) * 549755813888 + (-26066139 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193635586370319696265216 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS40.v.lo + (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi)) = N3.frac (-193635586370319696265216) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352221079757 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193635586370319696265216 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193635586370319696265216 : Int) * 1099511627776 < ((-352221079757 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS40.v.lo + (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi))) = N3.frac (-352221079757) 1099511627776 := FourierCross.rdnCert (-352221079757 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (52132277 : Int) * 1099511627776 = (-52132277 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo) = N3.frac (-52132277) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-88042236859 : Int) * 1099511627776 + (-52132277 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (-96817793173065220227072 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS40.v.hi + (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo)) = N3.frac (-96817793173065220227072) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger52 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352221079713 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96817793173065220227072 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger68 : (-96817793173065220227072 : Int) * 1099511627776 ≤ (-352221079713 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS40.v.hi + (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo))) = N3.frac (-352221079713) 1099511627776 := FourierCross.rupCert (-352221079713 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (52132277 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS40.d.lo + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS40.d.lo + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (26066139 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS40.d.hi + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS40.d.hi + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS40.c1 = q11LiteralEndpointPi082FS41.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS40.c1) - q11LiteralEndpointPi082FS40.c0) = q11LiteralEndpointPi082FS41.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS40.s1 = q11LiteralEndpointPi082FS41.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS40.s1) - q11LiteralEndpointPi082FS40.s0) = q11LiteralEndpointPi082FS41.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352221079757 : Int) * 1099511627776 = (-352221079757 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS40.v.lo + (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi))) = q11LiteralEndpointPi082FS41.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger95
  have hInteger97 : (-352221079713 : Int) * 1099511627776 = (-352221079713 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS40.v.hi + (q11LiteralEndpointPi082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo))) = q11LiteralEndpointPi082FS41.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger52 hInteger52 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS40.d.lo + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo))) = q11LiteralEndpointPi082FS41.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS40.d.hi + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi))) = q11LiteralEndpointPi082FS41.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS42 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176074577961 : Rat) / 549755813888), ((-352149155877 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS42_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 42 = q11LiteralEndpointPi082FS42 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 41 q11LiteralEndpointPi082FS41 q11LiteralEndpointPi082FS42
    q11LiteralEndpointPi082FS41_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS42.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS42.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS42.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS42.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS42.v.lo = N3.frac (-176074577961) 549755813888 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS42.v.hi = N3.frac (-352149155877) 1099511627776 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS42.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS42.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS41.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS41.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS41.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS41.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS41.v.lo = N3.frac (-352221079757) 1099511627776 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS41.v.hi = N3.frac (-352221079713) 1099511627776 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS41.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS41.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((71923835 : Rat) / 1099511627776) = N3.frac (71923835) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 41 (pt 0)).lo = ((71923835 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 41 (pt 0)).lo = N3.frac (71923835) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((17980959 : Rat) / 274877906944) = N3.frac (17980959) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 41 (pt 0)).hi = ((17980959 : Rat) / 274877906944) := by rfl
  have hBridge27 : (q11BTab.getD 41 (pt 0)).hi = N3.frac (17980959) 274877906944 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS41.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS41.c1) - q11LiteralEndpointPi082FS41.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS41.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS41.s1) - q11LiteralEndpointPi082FS41.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (41 : Nat) + 1 = 42 := by decide +kernel
  have hBridge41 : (42 : Rat) = N3.frac (42) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (42 : Int)
  have hBridge42 : (((41 : Nat) : Rat) + 1) = (42 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((41 : Nat) : Rat) + 1) = N3.frac (42) 1 := hBridge42.trans hBridge41
  have hInteger44 : (42 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS41.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (71923835 : Int) * 1099511627776 = (71923835 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo) = N3.frac (71923835) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352221079757 : Int) * 1099511627776 + (71923835 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387192091647742650089472 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS41.v.lo + (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo)) = N3.frac (-387192091647742650089472) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352149155922 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387192091647742650089472 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387192091647742650089472 : Int) * 1099511627776 < ((-352149155922 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS41.v.lo + (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo))) = N3.frac (-352149155922) 1099511627776 := FourierCross.rdnCert (-352149155922 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (17980959 : Int) * 274877906944 = (17980959 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi) = N3.frac (17980959) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352221079713 : Int) * 274877906944 + (17980959 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (-96798022899566156709888 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS41.v.hi + (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi)) = N3.frac (-96798022899566156709888) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352149155877 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96798022899566156709888 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger67 : (-96798022899566156709888 : Int) * 1099511627776 ≤ (-352149155877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS41.v.hi + (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi))) = N3.frac (-352149155877) 1099511627776 := FourierCross.rupCert (-352149155877 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (71923835 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS41.d.lo + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS41.d.lo + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (17980959 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge80 : (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS41.d.hi + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 274877906944 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 274877906944 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS41.d.hi + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS41.c1 = q11LiteralEndpointPi082FS42.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS41.c1) - q11LiteralEndpointPi082FS41.c0) = q11LiteralEndpointPi082FS42.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS41.s1 = q11LiteralEndpointPi082FS42.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS41.s1) - q11LiteralEndpointPi082FS41.s0) = q11LiteralEndpointPi082FS42.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-352149155922 : Int) * 549755813888 = (-176074577961 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS41.v.lo + (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo))) = q11LiteralEndpointPi082FS42.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger94 hInteger95
  have hInteger97 : (-352149155877 : Int) * 1099511627776 = (-352149155877 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS41.v.hi + (q11LiteralEndpointPi082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi))) = q11LiteralEndpointPi082FS42.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS41.d.lo + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo))) = q11LiteralEndpointPi082FS42.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS41.d.hi + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi))) = q11LiteralEndpointPi082FS42.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS43 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352196439487 : Rat) / 1099511627776), ((-22012277465 : Rat) / 68719476736)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS43_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 43 = q11LiteralEndpointPi082FS43 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 42 q11LiteralEndpointPi082FS42 q11LiteralEndpointPi082FS43
    q11LiteralEndpointPi082FS42_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS43.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS43.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS43.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS43.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS43.v.lo = N3.frac (-352196439487) 1099511627776 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS43.v.hi = N3.frac (-22012277465) 68719476736 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS43.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS43.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS42.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS42.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS42.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS42.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS42.v.lo = N3.frac (-176074577961) 549755813888 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS42.v.hi = N3.frac (-352149155877) 1099511627776 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS42.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS42.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((47283563 : Rat) / 1099511627776) = N3.frac (47283563) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 42 (pt 0)).lo = ((47283563 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 42 (pt 0)).lo = N3.frac (47283563) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((47283565 : Rat) / 1099511627776) = N3.frac (47283565) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 42 (pt 0)).hi = ((47283565 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 42 (pt 0)).hi = N3.frac (47283565) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS42.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS42.c1) - q11LiteralEndpointPi082FS42.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS42.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS42.s1) - q11LiteralEndpointPi082FS42.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (42 : Nat) + 1 = 43 := by decide +kernel
  have hBridge41 : (43 : Rat) = N3.frac (43) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (43 : Int)
  have hBridge42 : (((42 : Nat) : Rat) + 1) = (43 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((42 : Nat) : Rat) + 1) = N3.frac (43) 1 := hBridge42.trans hBridge41
  have hInteger44 : (43 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS42.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (47283565 : Int) * 1099511627776 = (-47283565 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi) = N3.frac (-47283565) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-176074577961 : Int) * 1099511627776 + (-47283565 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193622040238631426195456 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS42.v.lo + (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi)) = N3.frac (-193622040238631426195456) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352196439487 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193622040238631426195456 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193622040238631426195456 : Int) * 1099511627776 < ((-352196439487 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS42.v.lo + (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi))) = N3.frac (-352196439487) 1099511627776 := FourierCross.rdnCert (-352196439487 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (47283563 : Int) * 1099511627776 = (-47283563 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo) = N3.frac (-47283563) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352149155877 : Int) * 1099511627776 + (-47283563 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387244080425585805885440 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS42.v.hi + (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo)) = N3.frac (-387244080425585805885440) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger49 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352196439440 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387244080425585805885440 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387244080425585805885440 : Int) * 1099511627776 ≤ (-352196439440 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS42.v.hi + (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo))) = N3.frac (-352196439440) 1099511627776 := FourierCross.rupCert (-352196439440 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (47283563 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS42.d.lo + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS42.d.lo + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (47283565 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hBridge81 : (q11LiteralEndpointPi082FS42.d.hi + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger82 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpointPi082FS42.d.hi + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger75 hBridge81 hInteger82 hInteger76
  have hInteger84 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpointPi082FS42.c1 = q11LiteralEndpointPi082FS43.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS42.c1) - q11LiteralEndpointPi082FS42.c0) = q11LiteralEndpointPi082FS43.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger88 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS42.s1 = q11LiteralEndpointPi082FS43.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger88
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS42.s1) - q11LiteralEndpointPi082FS42.s0) = q11LiteralEndpointPi082FS43.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger91 : (-352196439487 : Int) * 1099511627776 = (-352196439487 : Int) * 1099511627776 := by decide +kernel
  have hBridge92 : (rdn (q11LiteralEndpointPi082FS42.v.lo + (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi))) = q11LiteralEndpointPi082FS43.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger91
  have hInteger93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger94 : (-352196439440 : Int) * 68719476736 = (-22012277465 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpointPi082FS42.v.hi + (q11LiteralEndpointPi082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo))) = q11LiteralEndpointPi082FS43.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger93 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpointPi082FS42.d.lo + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo))) = q11LiteralEndpointPi082FS43.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpointPi082FS42.d.hi + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi))) = q11LiteralEndpointPi082FS43.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger49 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge85, hBridge87, hBridge89, hBridge90, hBridge92, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpointPi082FS44 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352191987545 : Rat) / 1099511627776), ((-352191987497 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS44_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 44 = q11LiteralEndpointPi082FS44 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 43 q11LiteralEndpointPi082FS43 q11LiteralEndpointPi082FS44
    q11LiteralEndpointPi082FS43_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS44.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS44.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS44.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS44.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS44.v.lo = N3.frac (-352191987545) 1099511627776 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS44.v.hi = N3.frac (-352191987497) 1099511627776 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS44.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS44.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS43.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS43.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS43.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS43.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS43.v.lo = N3.frac (-352196439487) 1099511627776 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS43.v.hi = N3.frac (-22012277465) 68719476736 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS43.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS43.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((2225971 : Rat) / 549755813888) = N3.frac (2225971) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 43 (pt 0)).lo = ((2225971 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 43 (pt 0)).lo = N3.frac (2225971) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((4451943 : Rat) / 1099511627776) = N3.frac (4451943) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 43 (pt 0)).hi = ((4451943 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 43 (pt 0)).hi = N3.frac (4451943) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS43.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS43.c1) - q11LiteralEndpointPi082FS43.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS43.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS43.s1) - q11LiteralEndpointPi082FS43.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (43 : Nat) + 1 = 44 := by decide +kernel
  have hBridge41 : (44 : Rat) = N3.frac (44) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (44 : Int)
  have hBridge42 : (((43 : Nat) : Rat) + 1) = (44 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((43 : Nat) : Rat) + 1) = N3.frac (44) 1 := hBridge42.trans hBridge41
  have hInteger44 : (44 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS43.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (2225971 : Int) * 549755813888 = (2225971 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo) = N3.frac (2225971) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352196439487 : Int) * 549755813888 + (2225971 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193619592757633834024960 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS43.v.lo + (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo)) = N3.frac (-193619592757633834024960) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352191987545 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193619592757633834024960 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193619592757633834024960 : Int) * 1099511627776 < ((-352191987545 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS43.v.lo + (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo))) = N3.frac (-352191987545) 1099511627776 := FourierCross.rdnCert (-352191987545 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (4451943 : Int) * 1099511627776 = (4451943 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi) = N3.frac (4451943) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-22012277465 : Int) * 1099511627776 + (4451943 : Int) * 68719476736) * ((1 * 2 ^ 76 : Nat) : Int) = (-24202449091405694369792 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS43.v.hi + (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi)) = N3.frac (-24202449091405694369792) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger52 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352191987497 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (-24202449091405694369792 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger68 : (-24202449091405694369792 : Int) * 1099511627776 ≤ (-352191987497 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS43.v.hi + (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi))) = N3.frac (-352191987497) 1099511627776 := FourierCross.rupCert (-352191987497 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (2225971 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS43.d.lo + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS43.d.lo + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (4451943 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS43.d.hi + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS43.d.hi + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS43.c1 = q11LiteralEndpointPi082FS44.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS43.c1) - q11LiteralEndpointPi082FS43.c0) = q11LiteralEndpointPi082FS44.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS43.s1 = q11LiteralEndpointPi082FS44.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS43.s1) - q11LiteralEndpointPi082FS43.s0) = q11LiteralEndpointPi082FS44.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352191987545 : Int) * 1099511627776 = (-352191987545 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS43.v.lo + (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo))) = q11LiteralEndpointPi082FS44.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger95
  have hInteger97 : (-352191987497 : Int) * 1099511627776 = (-352191987497 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS43.v.hi + (q11LiteralEndpointPi082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi))) = q11LiteralEndpointPi082FS44.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger52 hInteger52 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS43.d.lo + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo))) = q11LiteralEndpointPi082FS44.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS43.d.hi + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi))) = q11LiteralEndpointPi082FS44.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS45 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176082986749 : Rat) / 549755813888), ((-352165973449 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS45_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 45 = q11LiteralEndpointPi082FS45 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 44 q11LiteralEndpointPi082FS44 q11LiteralEndpointPi082FS45
    q11LiteralEndpointPi082FS44_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS45.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS45.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS45.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS45.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS45.v.lo = N3.frac (-176082986749) 549755813888 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS45.v.hi = N3.frac (-352165973449) 1099511627776 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS45.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS45.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS44.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS44.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS44.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS44.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS44.v.lo = N3.frac (-352191987545) 1099511627776 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS44.v.hi = N3.frac (-352191987497) 1099511627776 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS44.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS44.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-812939 : Rat) / 34359738368) = N3.frac (-812939) 34359738368 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 44 (pt 0)).lo = ((-812939 : Rat) / 34359738368) := by rfl
  have hBridge24 : (q11BTab.getD 44 (pt 0)).lo = N3.frac (-812939) 34359738368 := hBridge23.trans hBridge22
  have hBridge25 : ((-26014047 : Rat) / 1099511627776) = N3.frac (-26014047) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 44 (pt 0)).hi = ((-26014047 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 44 (pt 0)).hi = N3.frac (-26014047) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS44.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS44.c1) - q11LiteralEndpointPi082FS44.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS44.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS44.s1) - q11LiteralEndpointPi082FS44.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (44 : Nat) + 1 = 45 := by decide +kernel
  have hBridge41 : (45 : Rat) = N3.frac (45) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (45 : Int)
  have hBridge42 : (((44 : Nat) : Rat) + 1) = (45 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((44 : Nat) : Rat) + 1) = N3.frac (45) 1 := hBridge42.trans hBridge41
  have hInteger44 : (45 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS44.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-26014047 : Int) * 1099511627776 = (26014047 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi) = N3.frac (26014047) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352191987545 : Int) * 1099511627776 + (26014047 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387210582768105656680448 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS44.v.lo + (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi)) = N3.frac (-387210582768105656680448) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352165973498 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387210582768105656680448 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387210582768105656680448 : Int) * 1099511627776 < ((-352165973498 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS44.v.lo + (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi))) = N3.frac (-352165973498) 1099511627776 := FourierCross.rdnCert (-352165973498 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (-812939 : Int) * 34359738368 = (812939 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo) = N3.frac (812939) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 75 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352191987497 : Int) * 34359738368 + (812939 : Int) * 1099511627776) * ((1 * 2 ^ 75 : Nat) : Int) = (-12100330709819674591232 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS44.v.hi + (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo)) = N3.frac (-12100330709819674591232) ((1 * 2 ^ 75 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 75) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352165973449 : Int) - 1) * ((1 * 2 ^ 75 : Nat) : Int) < (-12100330709819674591232 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37778931862957161709567 rfl
  have hInteger67 : (-12100330709819674591232 : Int) * 1099511627776 ≤ (-352165973449 : Int) * ((1 * 2 ^ 75 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS44.v.hi + (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo))) = N3.frac (-352165973449) 1099511627776 := FourierCross.rupCert (-352165973449 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-812939 : Int) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge72 : (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 34359738368 + (0 : Int) * 1) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS44.d.lo + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo)) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (34359738368 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 34359738368 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 34359738368 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS44.d.lo + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-26014047 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS44.d.hi + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS44.d.hi + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS44.c1 = q11LiteralEndpointPi082FS45.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS44.c1) - q11LiteralEndpointPi082FS44.c0) = q11LiteralEndpointPi082FS45.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS44.s1 = q11LiteralEndpointPi082FS45.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS44.s1) - q11LiteralEndpointPi082FS44.s0) = q11LiteralEndpointPi082FS45.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-352165973498 : Int) * 549755813888 = (-176082986749 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS44.v.lo + (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi))) = q11LiteralEndpointPi082FS45.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger94 hInteger95
  have hInteger97 : (-352165973449 : Int) * 1099511627776 = (-352165973449 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS44.v.hi + (q11LiteralEndpointPi082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo))) = q11LiteralEndpointPi082FS45.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS44.d.lo + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo))) = q11LiteralEndpointPi082FS45.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS44.d.hi + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi))) = q11LiteralEndpointPi082FS45.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS46 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352195652787 : Rat) / 1099511627776), ((-352195652737 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS46_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 46 = q11LiteralEndpointPi082FS46 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 45 q11LiteralEndpointPi082FS45 q11LiteralEndpointPi082FS46
    q11LiteralEndpointPi082FS45_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS46.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS46.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS46.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS46.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS46.v.lo = N3.frac (-352195652787) 1099511627776 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS46.v.hi = N3.frac (-352195652737) 1099511627776 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS46.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS46.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS45.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS45.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS45.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS45.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS45.v.lo = N3.frac (-176082986749) 549755813888 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS45.v.hi = N3.frac (-352165973449) 1099511627776 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS45.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS45.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-29679289 : Rat) / 1099511627776) = N3.frac (-29679289) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 45 (pt 0)).lo = ((-29679289 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 45 (pt 0)).lo = N3.frac (-29679289) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-3709911 : Rat) / 137438953472) = N3.frac (-3709911) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 45 (pt 0)).hi = ((-3709911 : Rat) / 137438953472) := by rfl
  have hBridge27 : (q11BTab.getD 45 (pt 0)).hi = N3.frac (-3709911) 137438953472 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS45.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS45.c1) - q11LiteralEndpointPi082FS45.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS45.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS45.s1) - q11LiteralEndpointPi082FS45.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (45 : Nat) + 1 = 46 := by decide +kernel
  have hBridge41 : (46 : Rat) = N3.frac (46) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (46 : Int)
  have hBridge42 : (((45 : Nat) : Rat) + 1) = (46 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((45 : Nat) : Rat) + 1) = N3.frac (46) 1 := hBridge42.trans hBridge41
  have hInteger44 : (46 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS45.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-29679289 : Int) * 1099511627776 = (-29679289 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo) = N3.frac (-29679289) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-176082986749 : Int) * 1099511627776 + (-29679289 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193621607745732640505856 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS45.v.lo + (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo)) = N3.frac (-193621607745732640505856) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352195652787 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193621607745732640505856 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193621607745732640505856 : Int) * 1099511627776 < ((-352195652787 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS45.v.lo + (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo))) = N3.frac (-352195652787) 1099511627776 := FourierCross.rdnCert (-352195652787 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (-3709911 : Int) * 137438953472 = (-3709911 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi) = N3.frac (-3709911) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-352165973449 : Int) * 137438953472 + (-3709911 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (-48405401929561212452864 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS45.v.hi + (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi)) = N3.frac (-48405401929561212452864) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352195652737 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (-48405401929561212452864 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger68 : (-48405401929561212452864 : Int) * 1099511627776 ≤ (-352195652737 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS45.v.hi + (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi))) = N3.frac (-352195652737) 1099511627776 := FourierCross.rupCert (-352195652737 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-29679289 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS45.d.lo + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS45.d.lo + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-3709911 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge81 : (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger80)
  have hInteger82 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS45.d.hi + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger82)
  have hInteger84 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 137438953472 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 137438953472 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS45.d.hi + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS45.c1 = q11LiteralEndpointPi082FS46.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS45.c1) - q11LiteralEndpointPi082FS45.c0) = q11LiteralEndpointPi082FS46.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS45.s1 = q11LiteralEndpointPi082FS46.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS45.s1) - q11LiteralEndpointPi082FS45.s0) = q11LiteralEndpointPi082FS46.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352195652787 : Int) * 1099511627776 = (-352195652787 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS45.v.lo + (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo))) = q11LiteralEndpointPi082FS46.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger95
  have hInteger97 : (-352195652737 : Int) * 1099511627776 = (-352195652737 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS45.v.hi + (q11LiteralEndpointPi082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi))) = q11LiteralEndpointPi082FS46.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS45.d.lo + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo))) = q11LiteralEndpointPi082FS46.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS45.d.hi + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi))) = q11LiteralEndpointPi082FS46.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS47 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352181241617 : Rat) / 1099511627776), ((-176090620783 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS47_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 47 = q11LiteralEndpointPi082FS47 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 46 q11LiteralEndpointPi082FS46 q11LiteralEndpointPi082FS47
    q11LiteralEndpointPi082FS46_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS47.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS47.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS47.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS47.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS47.v.lo = N3.frac (-352181241617) 1099511627776 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS47.v.hi = N3.frac (-176090620783) 549755813888 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS47.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS47.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS46.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS46.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS46.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS46.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS46.v.lo = N3.frac (-352195652787) 1099511627776 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS46.v.hi = N3.frac (-352195652737) 1099511627776 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS46.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS46.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-14411171 : Rat) / 1099511627776) = N3.frac (-14411171) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 46 (pt 0)).lo = ((-14411171 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 46 (pt 0)).lo = N3.frac (-14411171) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-7205585 : Rat) / 549755813888) = N3.frac (-7205585) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 46 (pt 0)).hi = ((-7205585 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 46 (pt 0)).hi = N3.frac (-7205585) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS46.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS46.c1) - q11LiteralEndpointPi082FS46.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS46.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS46.s1) - q11LiteralEndpointPi082FS46.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (46 : Nat) + 1 = 47 := by decide +kernel
  have hBridge41 : (47 : Rat) = N3.frac (47) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (47 : Int)
  have hBridge42 : (((46 : Nat) : Rat) + 1) = (47 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((46 : Nat) : Rat) + 1) = N3.frac (47) 1 := hBridge42.trans hBridge41
  have hInteger44 : (47 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS46.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-7205585 : Int) * 549755813888 = (7205585 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi) = N3.frac (7205585) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352195652787 : Int) * 549755813888 + (7205585 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193613685121240212176896 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS46.v.lo + (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi)) = N3.frac (-193613685121240212176896) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352181241617 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193613685121240212176896 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193613685121240212176896 : Int) * 1099511627776 < ((-352181241617 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS46.v.lo + (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi))) = N3.frac (-352181241617) 1099511627776 := FourierCross.rdnCert (-352181241617 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (-14411171 : Int) * 1099511627776 = (14411171 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo) = N3.frac (14411171) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352195652737 : Int) * 1099511627776 + (14411171 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387227370186405331337216 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS46.v.hi + (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo)) = N3.frac (-387227370186405331337216) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352181241566 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-387227370186405331337216 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-387227370186405331337216 : Int) * 1099511627776 ≤ (-352181241566 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS46.v.hi + (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo))) = N3.frac (-352181241566) 1099511627776 := FourierCross.rupCert (-352181241566 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-14411171 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS46.d.lo + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS46.d.lo + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-7205585 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS46.d.hi + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS46.d.hi + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS46.c1 = q11LiteralEndpointPi082FS47.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS46.c1) - q11LiteralEndpointPi082FS46.c0) = q11LiteralEndpointPi082FS47.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS46.s1 = q11LiteralEndpointPi082FS47.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS46.s1) - q11LiteralEndpointPi082FS46.s0) = q11LiteralEndpointPi082FS47.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352181241617 : Int) * 1099511627776 = (-352181241617 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS46.v.lo + (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi))) = q11LiteralEndpointPi082FS47.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (-352181241566 : Int) * 549755813888 = (-176090620783 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS46.v.hi + (q11LiteralEndpointPi082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo))) = q11LiteralEndpointPi082FS47.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger49 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS46.d.lo + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo))) = q11LiteralEndpointPi082FS47.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS46.d.hi + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi))) = q11LiteralEndpointPi082FS47.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩

end Li2Lean.P0.Q11Data
end
