/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.EndpointPi.States08_15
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
def q11LiteralEndpointPi082FS16 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-351971715589 : Rat) / 1099511627776), ((-87992928893 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS16_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 16 = q11LiteralEndpointPi082FS16 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 15 q11LiteralEndpointPi082FS15 q11LiteralEndpointPi082FS16
    q11LiteralEndpointPi082FS15_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS16.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS16.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS16.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS16.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS16.v.lo = N3.frac (-351971715589) 1099511627776 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS16.v.hi = N3.frac (-87992928893) 274877906944 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS16.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS16.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS15.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS15.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS15.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS15.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS15.v.lo = N3.frac (-351967092103) 1099511627776 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS15.v.hi = N3.frac (-351967092087) 1099511627776 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS15.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS15.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-2311743 : Rat) / 549755813888) = N3.frac (-2311743) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 15 (pt 0)).lo = ((-2311743 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 15 (pt 0)).lo = N3.frac (-2311743) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-4623485 : Rat) / 1099511627776) = N3.frac (-4623485) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 15 (pt 0)).hi = ((-4623485 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 15 (pt 0)).hi = N3.frac (-4623485) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS15.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS15.c1) - q11LiteralEndpointPi082FS15.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS15.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS15.s1) - q11LiteralEndpointPi082FS15.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (15 : Nat) + 1 = 16 := by decide +kernel
  have hBridge41 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (16 : Int)
  have hBridge42 : (((15 : Nat) : Rat) + 1) = (16 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((15 : Nat) : Rat) + 1) = N3.frac (16) 1 := hBridge42.trans hBridge41
  have hInteger44 : (16 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS15.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-2311743 : Int) * 549755813888 = (-2311743 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo) = N3.frac (-2311743) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-351967092103 : Int) * 549755813888 + (-2311743 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193498496969186352300032 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS15.v.lo + (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo)) = N3.frac (-193498496969186352300032) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351971715589 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193498496969186352300032 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193498496969186352300032 : Int) * 1099511627776 < ((-351971715589 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS15.v.lo + (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo))) = N3.frac (-351971715589) 1099511627776 := FourierCross.rdnCert (-351971715589 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (-4623485 : Int) * 1099511627776 = (-4623485 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi) = N3.frac (-4623485) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-351967092087 : Int) * 1099511627776 + (-4623485 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-386996993919681006927872 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS15.v.hi + (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi)) = N3.frac (-386996993919681006927872) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-351971715572 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-386996993919681006927872 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-386996993919681006927872 : Int) * 1099511627776 ≤ (-351971715572 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS15.v.hi + (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi))) = N3.frac (-351971715572) 1099511627776 := FourierCross.rupCert (-351971715572 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-2311743 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS15.d.lo + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS15.d.lo + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-4623485 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS15.d.hi + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS15.d.hi + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS15.c1 = q11LiteralEndpointPi082FS16.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS15.c1) - q11LiteralEndpointPi082FS15.c0) = q11LiteralEndpointPi082FS16.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS15.s1 = q11LiteralEndpointPi082FS16.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS15.s1) - q11LiteralEndpointPi082FS15.s0) = q11LiteralEndpointPi082FS16.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-351971715589 : Int) * 1099511627776 = (-351971715589 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS15.v.lo + (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo))) = q11LiteralEndpointPi082FS16.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger97 : (-351971715572 : Int) * 274877906944 = (-87992928893 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS15.v.hi + (q11LiteralEndpointPi082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi))) = q11LiteralEndpointPi082FS16.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger96 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS15.d.lo + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo))) = q11LiteralEndpointPi082FS16.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS15.d.hi + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi))) = q11LiteralEndpointPi082FS16.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS17 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352609197971 : Rat) / 1099511627776), ((-2754759359 : Rat) / 8589934592)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS17_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 17 = q11LiteralEndpointPi082FS17 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 16 q11LiteralEndpointPi082FS16 q11LiteralEndpointPi082FS17
    q11LiteralEndpointPi082FS16_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS17.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS17.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS17.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS17.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS17.v.lo = N3.frac (-352609197971) 1099511627776 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS17.v.hi = N3.frac (-2754759359) 8589934592 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS17.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS17.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS16.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS16.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS16.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS16.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS16.v.lo = N3.frac (-351971715589) 1099511627776 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS16.v.hi = N3.frac (-87992928893) 274877906944 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS16.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS16.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((159370595 : Rat) / 274877906944) = N3.frac (159370595) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 16 (pt 0)).lo = ((159370595 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 16 (pt 0)).lo = N3.frac (159370595) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((318741191 : Rat) / 549755813888) = N3.frac (318741191) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 16 (pt 0)).hi = ((318741191 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 16 (pt 0)).hi = N3.frac (318741191) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS16.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS16.c1) - q11LiteralEndpointPi082FS16.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS16.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS16.s1) - q11LiteralEndpointPi082FS16.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (16 : Nat) + 1 = 17 := by decide +kernel
  have hBridge41 : (17 : Rat) = N3.frac (17) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (17 : Int)
  have hBridge42 : (((16 : Nat) : Rat) + 1) = (17 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((16 : Nat) : Rat) + 1) = N3.frac (17) 1 := hBridge42.trans hBridge41
  have hInteger44 : (17 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS16.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (318741191 : Int) * 549755813888 = (-318741191 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi) = N3.frac (-318741191) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-351971715589 : Int) * 549755813888 + (-318741191 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193848956614942023221248 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS16.v.lo + (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi)) = N3.frac (-193848956614942023221248) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352609197971 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193848956614942023221248 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193848956614942023221248 : Int) * 1099511627776 < ((-352609197971 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS16.v.lo + (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi))) = N3.frac (-352609197971) 1099511627776 := FourierCross.rdnCert (-352609197971 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (-1 : Int) * (159370595 : Int) * 274877906944 = (-159370595 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo) = N3.frac (-159370595) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-87992928893 : Int) * 274877906944 + (-159370595 : Int) * 274877906944) * ((1 * 2 ^ 76 : Nat) : Int) = (-24231119575562082844672 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS16.v.hi + (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo)) = N3.frac (-24231119575562082844672) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger60 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352609197952 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (-24231119575562082844672 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger68 : (-24231119575562082844672 : Int) * 1099511627776 ≤ (-352609197952 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS16.v.hi + (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo))) = N3.frac (-352609197952) 1099511627776 := FourierCross.rupCert (-352609197952 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (159370595 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge73 : (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger72)
  have hInteger74 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS16.d.lo + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger74)
  have hInteger76 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS16.d.lo + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (318741191 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger80)
  have hInteger82 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS16.d.hi + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger82)
  have hInteger84 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS16.d.hi + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS16.c1 = q11LiteralEndpointPi082FS17.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS16.c1) - q11LiteralEndpointPi082FS16.c0) = q11LiteralEndpointPi082FS17.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS16.s1 = q11LiteralEndpointPi082FS17.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS16.s1) - q11LiteralEndpointPi082FS16.s0) = q11LiteralEndpointPi082FS17.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352609197971 : Int) * 1099511627776 = (-352609197971 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS16.v.lo + (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi))) = q11LiteralEndpointPi082FS17.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger95
  have hInteger97 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger98 : (-352609197952 : Int) * 8589934592 = (-2754759359 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rup (q11LiteralEndpointPi082FS16.v.hi + (q11LiteralEndpointPi082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo))) = q11LiteralEndpointPi082FS17.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger52 hInteger97 hInteger98
  have hInteger100 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge101 : (rdn (q11LiteralEndpointPi082FS16.d.lo + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo))) = q11LiteralEndpointPi082FS17.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger52 hInteger28 hInteger100
  have hBridge102 : (rup (q11LiteralEndpointPi082FS16.d.hi + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi))) = q11LiteralEndpointPi082FS17.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger52 hInteger28 hInteger100
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge99, hBridge101, hBridge102⟩
def q11LiteralEndpointPi082FS18 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-351825444907 : Rat) / 1099511627776), ((-351825444887 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS18_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 18 = q11LiteralEndpointPi082FS18 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 17 q11LiteralEndpointPi082FS17 q11LiteralEndpointPi082FS18
    q11LiteralEndpointPi082FS17_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS18.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS18.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS18.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS18.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS18.v.lo = N3.frac (-351825444907) 1099511627776 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS18.v.hi = N3.frac (-351825444887) 1099511627776 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS18.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS18.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS17.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS17.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS17.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS17.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS17.v.lo = N3.frac (-352609197971) 1099511627776 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS17.v.hi = N3.frac (-2754759359) 8589934592 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS17.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS17.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((97969133 : Rat) / 137438953472) = N3.frac (97969133) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 17 (pt 0)).lo = ((97969133 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 17 (pt 0)).lo = N3.frac (97969133) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((783753065 : Rat) / 1099511627776) = N3.frac (783753065) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 17 (pt 0)).hi = ((783753065 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 17 (pt 0)).hi = N3.frac (783753065) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS17.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS17.c1) - q11LiteralEndpointPi082FS17.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS17.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS17.s1) - q11LiteralEndpointPi082FS17.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (17 : Nat) + 1 = 18 := by decide +kernel
  have hBridge41 : (18 : Rat) = N3.frac (18) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (18 : Int)
  have hBridge42 : (((17 : Nat) : Rat) + 1) = (18 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((17 : Nat) : Rat) + 1) = N3.frac (18) 1 := hBridge42.trans hBridge41
  have hInteger44 : (18 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS17.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (97969133 : Int) * 137438953472 = (97969133 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo) = N3.frac (97969133) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352609197971 : Int) * 137438953472 + (97969133 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (-48354520952838872367104 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS17.v.lo + (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo)) = N3.frac (-48354520952838872367104) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351825444907 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48354520952838872367104 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48354520952838872367104 : Int) * 1099511627776 < ((-351825444907 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS17.v.lo + (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo))) = N3.frac (-351825444907) 1099511627776 := FourierCross.rdnCert (-351825444907 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (783753065 : Int) * 1099511627776 = (783753065 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi) = N3.frac (783753065) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 73 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-2754759359 : Int) * 1099511627776 + (783753065 : Int) * 8589934592) * ((1 * 2 ^ 73 : Nat) : Int) = (-3022157559380630831104 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS17.v.hi + (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi)) = N3.frac (-3022157559380630831104) ((1 * 2 ^ 73 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger52 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 73) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-351825444887 : Int) - 1) * ((1 * 2 ^ 73 : Nat) : Int) < (-3022157559380630831104 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9444732965739290427391 rfl
  have hInteger68 : (-3022157559380630831104 : Int) * 1099511627776 ≤ (-351825444887 : Int) * ((1 * 2 ^ 73 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS17.v.hi + (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi))) = N3.frac (-351825444887) 1099511627776 := FourierCross.rupCert (-351825444887 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (97969133 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge73 : (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS17.d.lo + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS17.d.lo + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (783753065 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS17.d.hi + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS17.d.hi + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS17.c1 = q11LiteralEndpointPi082FS18.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS17.c1) - q11LiteralEndpointPi082FS17.c0) = q11LiteralEndpointPi082FS18.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS17.s1 = q11LiteralEndpointPi082FS18.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS17.s1) - q11LiteralEndpointPi082FS17.s0) = q11LiteralEndpointPi082FS18.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-351825444907 : Int) * 1099511627776 = (-351825444907 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS17.v.lo + (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo))) = q11LiteralEndpointPi082FS18.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger95
  have hInteger97 : (-351825444887 : Int) * 1099511627776 = (-351825444887 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS17.v.hi + (q11LiteralEndpointPi082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi))) = q11LiteralEndpointPi082FS18.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger52 hInteger52 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS17.d.lo + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo))) = q11LiteralEndpointPi082FS18.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS17.d.hi + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi))) = q11LiteralEndpointPi082FS18.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS19 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-176143768271 : Rat) / 549755813888), ((-352287536521 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS19_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 19 = q11LiteralEndpointPi082FS19 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 18 q11LiteralEndpointPi082FS18 q11LiteralEndpointPi082FS19
    q11LiteralEndpointPi082FS18_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS19.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS19.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS19.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS19.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS19.v.lo = N3.frac (-176143768271) 549755813888 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS19.v.hi = N3.frac (-352287536521) 1099511627776 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS19.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS19.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS18.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS18.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS18.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS18.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS18.v.lo = N3.frac (-351825444907) 1099511627776 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS18.v.hi = N3.frac (-351825444887) 1099511627776 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS18.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS18.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((231045817 : Rat) / 549755813888) = N3.frac (231045817) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 18 (pt 0)).lo = ((231045817 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 18 (pt 0)).lo = N3.frac (231045817) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((462091635 : Rat) / 1099511627776) = N3.frac (462091635) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 18 (pt 0)).hi = ((462091635 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 18 (pt 0)).hi = N3.frac (462091635) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS18.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS18.c1) - q11LiteralEndpointPi082FS18.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS18.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS18.s1) - q11LiteralEndpointPi082FS18.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (18 : Nat) + 1 = 19 := by decide +kernel
  have hBridge41 : (19 : Rat) = N3.frac (19) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (19 : Int)
  have hBridge42 : (((18 : Nat) : Rat) + 1) = (19 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((18 : Nat) : Rat) + 1) = N3.frac (19) 1 := hBridge42.trans hBridge41
  have hInteger44 : (19 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS18.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (462091635 : Int) * 1099511627776 = (-462091635 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi) = N3.frac (-462091635) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-351825444907 : Int) * 1099511627776 + (-462091635 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387344242748491502190592 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS18.v.lo + (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi)) = N3.frac (-387344242748491502190592) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352287536542 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387344242748491502190592 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387344242748491502190592 : Int) * 1099511627776 < ((-352287536542 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS18.v.lo + (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi))) = N3.frac (-352287536542) 1099511627776 := FourierCross.rdnCert (-352287536542 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (231045817 : Int) * 549755813888 = (-231045817 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo) = N3.frac (-231045817) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-351825444887 : Int) * 549755813888 + (-231045817 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193672121362700879003648 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS18.v.hi + (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo)) = N3.frac (-193672121362700879003648) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352287536521 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193672121362700879003648 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (-193672121362700879003648 : Int) * 1099511627776 ≤ (-352287536521 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS18.v.hi + (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo))) = N3.frac (-352287536521) 1099511627776 := FourierCross.rupCert (-352287536521 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (231045817 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS18.d.lo + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS18.d.lo + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (462091635 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS18.d.hi + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS18.d.hi + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS18.c1 = q11LiteralEndpointPi082FS19.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS18.c1) - q11LiteralEndpointPi082FS18.c0) = q11LiteralEndpointPi082FS19.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS18.s1 = q11LiteralEndpointPi082FS19.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS18.s1) - q11LiteralEndpointPi082FS18.s0) = q11LiteralEndpointPi082FS19.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-352287536542 : Int) * 549755813888 = (-176143768271 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS18.v.lo + (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi))) = q11LiteralEndpointPi082FS19.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger59 hInteger94
  have hInteger96 : (-352287536521 : Int) * 1099511627776 = (-352287536521 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS18.v.hi + (q11LiteralEndpointPi082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo))) = q11LiteralEndpointPi082FS19.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS18.d.lo + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo))) = q11LiteralEndpointPi082FS19.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS18.d.hi + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi))) = q11LiteralEndpointPi082FS19.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpointPi082FS20 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352344343323 : Rat) / 1099511627776), ((-352344343301 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS20_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 20 = q11LiteralEndpointPi082FS20 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 19 q11LiteralEndpointPi082FS19 q11LiteralEndpointPi082FS20
    q11LiteralEndpointPi082FS19_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS20.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS20.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS20.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS20.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS20.v.lo = N3.frac (-352344343323) 1099511627776 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS20.v.hi = N3.frac (-352344343301) 1099511627776 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS20.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS20.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS19.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS19.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS19.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS19.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS19.v.lo = N3.frac (-176143768271) 549755813888 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS19.v.hi = N3.frac (-352287536521) 1099511627776 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS19.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS19.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-56806781 : Rat) / 1099511627776) = N3.frac (-56806781) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 19 (pt 0)).lo = ((-56806781 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 19 (pt 0)).lo = N3.frac (-56806781) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-14201695 : Rat) / 274877906944) = N3.frac (-14201695) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 19 (pt 0)).hi = ((-14201695 : Rat) / 274877906944) := by rfl
  have hBridge27 : (q11BTab.getD 19 (pt 0)).hi = N3.frac (-14201695) 274877906944 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS19.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS19.c1) - q11LiteralEndpointPi082FS19.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS19.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS19.s1) - q11LiteralEndpointPi082FS19.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (19 : Nat) + 1 = 20 := by decide +kernel
  have hBridge41 : (20 : Rat) = N3.frac (20) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (20 : Int)
  have hBridge42 : (((19 : Nat) : Rat) + 1) = (20 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((19 : Nat) : Rat) + 1) = N3.frac (20) 1 := hBridge42.trans hBridge41
  have hInteger44 : (20 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS19.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-56806781 : Int) * 1099511627776 = (-56806781 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo) = N3.frac (-56806781) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-176143768271 : Int) * 1099511627776 + (-56806781 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193703351232368763469824 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS19.v.lo + (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo)) = N3.frac (-193703351232368763469824) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352344343323 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193703351232368763469824 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193703351232368763469824 : Int) * 1099511627776 < ((-352344343323 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS19.v.lo + (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo))) = N3.frac (-352344343323) 1099511627776 := FourierCross.rdnCert (-352344343323 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (1 : Int) * (-14201695 : Int) * 274877906944 = (-14201695 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge62 : (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi) = N3.frac (-14201695) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger61)
  have hInteger63 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-352287536521 : Int) * 274877906944 + (-14201695 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (-96851675610137067782144 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS19.v.hi + (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi)) = N3.frac (-96851675610137067782144) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge62).trans (N3.add hInteger49 hInteger60 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352344343301 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (-96851675610137067782144 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger68 : (-96851675610137067782144 : Int) * 1099511627776 ≤ (-352344343301 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS19.v.hi + (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi))) = N3.frac (-352344343301) 1099511627776 := FourierCross.rupCert (-352344343301 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-56806781 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS19.d.lo + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS19.d.lo + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-14201695 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge81 : (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger60 hInteger60 hInteger80)
  have hInteger82 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS19.d.hi + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger60 hInteger60 hInteger82)
  have hInteger84 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 274877906944 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 274877906944 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS19.d.hi + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS19.c1 = q11LiteralEndpointPi082FS20.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS19.c1) - q11LiteralEndpointPi082FS19.c0) = q11LiteralEndpointPi082FS20.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS19.s1 = q11LiteralEndpointPi082FS20.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS19.s1) - q11LiteralEndpointPi082FS19.s0) = q11LiteralEndpointPi082FS20.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352344343323 : Int) * 1099511627776 = (-352344343323 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS19.v.lo + (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo))) = q11LiteralEndpointPi082FS20.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger49 hInteger49 hInteger95
  have hInteger97 : (-352344343301 : Int) * 1099511627776 = (-352344343301 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS19.v.hi + (q11LiteralEndpointPi082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi))) = q11LiteralEndpointPi082FS20.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS19.d.lo + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo))) = q11LiteralEndpointPi082FS20.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS19.d.hi + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi))) = q11LiteralEndpointPi082FS20.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS21 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-351892522601 : Rat) / 1099511627776), ((-175946261289 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS21_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 21 = q11LiteralEndpointPi082FS21 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 20 q11LiteralEndpointPi082FS20 q11LiteralEndpointPi082FS21
    q11LiteralEndpointPi082FS20_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS21.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS21.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS21.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS21.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS21.v.lo = N3.frac (-351892522601) 1099511627776 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS21.v.hi = N3.frac (-175946261289) 549755813888 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS21.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS21.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS20.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS20.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS20.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS20.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS20.v.lo = N3.frac (-352344343323) 1099511627776 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS20.v.hi = N3.frac (-352344343301) 1099511627776 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS20.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS20.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-451820723 : Rat) / 1099511627776) = N3.frac (-451820723) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 20 (pt 0)).lo = ((-451820723 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 20 (pt 0)).lo = N3.frac (-451820723) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-225910361 : Rat) / 549755813888) = N3.frac (-225910361) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 20 (pt 0)).hi = ((-225910361 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 20 (pt 0)).hi = N3.frac (-225910361) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS20.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS20.c1) - q11LiteralEndpointPi082FS20.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS20.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS20.s1) - q11LiteralEndpointPi082FS20.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (20 : Nat) + 1 = 21 := by decide +kernel
  have hBridge41 : (21 : Rat) = N3.frac (21) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (21 : Int)
  have hBridge42 : (((20 : Nat) : Rat) + 1) = (21 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((20 : Nat) : Rat) + 1) = N3.frac (21) 1 := hBridge42.trans hBridge41
  have hInteger44 : (21 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS20.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-225910361 : Int) * 549755813888 = (225910361 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi) = N3.frac (225910361) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-352344343323 : Int) * 549755813888 + (225910361 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193454960163614189682688 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS20.v.lo + (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi)) = N3.frac (-193454960163614189682688) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-351892522601 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (-193454960163614189682688 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-193454960163614189682688 : Int) * 1099511627776 < ((-351892522601 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS20.v.lo + (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi))) = N3.frac (-351892522601) 1099511627776 := FourierCross.rdnCert (-351892522601 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (-1 : Int) * (-451820723 : Int) * 1099511627776 = (451820723 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo) = N3.frac (451820723) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352344343301 : Int) * 1099511627776 + (451820723 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-386909920301939611926528 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS20.v.hi + (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo)) = N3.frac (-386909920301939611926528) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger52 hInteger52 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-351892522578 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (-386909920301939611926528 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (-386909920301939611926528 : Int) * 1099511627776 ≤ (-351892522578 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS20.v.hi + (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo))) = N3.frac (-351892522578) 1099511627776 := FourierCross.rupCert (-351892522578 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-451820723 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS20.d.lo + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS20.d.lo + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-225910361 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS20.d.hi + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS20.d.hi + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS20.c1 = q11LiteralEndpointPi082FS21.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS20.c1) - q11LiteralEndpointPi082FS20.c0) = q11LiteralEndpointPi082FS21.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS20.s1 = q11LiteralEndpointPi082FS21.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS20.s1) - q11LiteralEndpointPi082FS20.s0) = q11LiteralEndpointPi082FS21.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (-351892522601 : Int) * 1099511627776 = (-351892522601 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpointPi082FS20.v.lo + (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi))) = q11LiteralEndpointPi082FS21.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger94
  have hInteger96 : (-351892522578 : Int) * 549755813888 = (-175946261289 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpointPi082FS20.v.hi + (q11LiteralEndpointPi082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo))) = q11LiteralEndpointPi082FS21.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger52 hInteger49 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpointPi082FS20.d.lo + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo))) = q11LiteralEndpointPi082FS21.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger52 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpointPi082FS20.d.hi + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi))) = q11LiteralEndpointPi082FS21.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger52 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpointPi082FS22 : FS := ⟨((1 : Rat) / 1), ((-1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-352422143569 : Rat) / 1099511627776), ((-352422143545 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS22_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 22 = q11LiteralEndpointPi082FS22 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 21 q11LiteralEndpointPi082FS21 q11LiteralEndpointPi082FS22
    q11LiteralEndpointPi082FS21_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS22.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS22.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS22.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS22.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS22.v.lo = N3.frac (-352422143569) 1099511627776 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS22.v.hi = N3.frac (-352422143545) 1099511627776 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS22.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS22.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS21.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS21.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS21.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS21.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS21.v.lo = N3.frac (-351892522601) 1099511627776 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS21.v.hi = N3.frac (-175946261289) 549755813888 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS21.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS21.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-66202621 : Rat) / 137438953472) = N3.frac (-66202621) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 21 (pt 0)).lo = ((-66202621 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 21 (pt 0)).lo = N3.frac (-66202621) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((-529620967 : Rat) / 1099511627776) = N3.frac (-529620967) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 21 (pt 0)).hi = ((-529620967 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 21 (pt 0)).hi = N3.frac (-529620967) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS21.c1) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((-2 : Int) * 1 - (-1 : Int) * 1) * 1 = (-1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS21.c1) - q11LiteralEndpointPi082FS21.c0) = N3.frac (-1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS21.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS21.s1) - q11LiteralEndpointPi082FS21.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (21 : Nat) + 1 = 22 := by decide +kernel
  have hBridge41 : (22 : Rat) = N3.frac (22) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (22 : Int)
  have hBridge42 : (((21 : Nat) : Rat) + 1) = (22 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((21 : Nat) : Rat) + 1) = N3.frac (22) 1 := hBridge42.trans hBridge41
  have hInteger44 : (22 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge48 : (0 : Rat) ≤ q11LiteralEndpointPi082FS21.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger46 hInteger46 hInteger47
  have hInteger49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (1 : Int) * (-66202621 : Int) * 137438953472 = (-66202621 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo) = N3.frac (-66202621) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger53 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger54 : ((-351892522601 : Int) * 137438953472 + (-66202621 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (-48436530592482295021568 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge55 : (q11LiteralEndpointPi082FS21.v.lo + (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo)) = N3.frac (-48436530592482295021568) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger52 hInteger49 hInteger53 hInteger54)
  have hInteger56 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger57 : (-352422143569 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (-48436530592482295021568 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger58 : (-48436530592482295021568 : Int) * 1099511627776 < ((-352422143569 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge59 : (rdn (q11LiteralEndpointPi082FS21.v.lo + (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo))) = N3.frac (-352422143569) 1099511627776 := FourierCross.rdnCert (-352422143569 : Int) hInteger56 hBridge55 hInteger57 hInteger58
  have hInteger60 : (1 : Int) * (-529620967 : Int) * 1099511627776 = (-529620967 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi) = N3.frac (-529620967) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger60)
  have hInteger62 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((-175946261289 : Int) * 1099511627776 + (-529620967 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (-193746122356735040552960 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpointPi082FS21.v.hi + (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi)) = N3.frac (-193746122356735040552960) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger52 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((-352422143545 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193746122356735040552960 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger68 : (-193746122356735040552960 : Int) * 1099511627776 ≤ (-352422143545 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpointPi082FS21.v.hi + (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi))) = N3.frac (-352422143545) 1099511627776 := FourierCross.rupCert (-352422143545 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger70
  have hInteger72 : (0 : Int) * (-66202621 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge73 : (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger72)
  have hInteger74 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralEndpointPi082FS21.d.lo + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger74)
  have hInteger76 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpointPi082FS21.d.lo + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-529620967 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger52 hInteger52 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpointPi082FS21.d.hi + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger52 hInteger52 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpointPi082FS21.d.hi + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpointPi082FS21.c1 = q11LiteralEndpointPi082FS22.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger90 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS21.c1) - q11LiteralEndpointPi082FS21.c0) = q11LiteralEndpointPi082FS22.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger92 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge93 : q11LiteralEndpointPi082FS21.s1 = q11LiteralEndpointPi082FS22.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger92
  have hBridge94 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS21.s1) - q11LiteralEndpointPi082FS21.s0) = q11LiteralEndpointPi082FS22.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger92
  have hInteger95 : (-352422143569 : Int) * 1099511627776 = (-352422143569 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS21.v.lo + (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo))) = q11LiteralEndpointPi082FS22.v.lo := by simpa only [hBridge59, hBridge5] using N3.eq hInteger52 hInteger52 hInteger95
  have hInteger97 : (-352422143545 : Int) * 1099511627776 = (-352422143545 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS21.v.hi + (q11LiteralEndpointPi082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi))) = q11LiteralEndpointPi082FS22.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger52 hInteger52 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS21.d.lo + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo))) = q11LiteralEndpointPi082FS22.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger52 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS21.d.hi + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi))) = q11LiteralEndpointPi082FS22.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger52 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge48, if_pos hBridge71]
  exact ⟨hBridge89, hBridge91, hBridge93, hBridge94, hBridge96, hBridge98, hBridge100, hBridge101⟩
def q11LiteralEndpointPi082FS23 : FS := ⟨((-1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((-2750938409 : Rat) / 8589934592), ((-352120116327 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpointPi082FS23_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 23 = q11LiteralEndpointPi082FS23 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (-1 : Rat) (0 : Rat) 22 q11LiteralEndpointPi082FS22 q11LiteralEndpointPi082FS23
    q11LiteralEndpointPi082FS22_exact ?_
  have hBridge1 : q11LiteralEndpointPi082FS23.c0 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpointPi082FS23.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpointPi082FS23.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpointPi082FS23.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpointPi082FS23.v.lo = N3.frac (-2750938409) 8589934592 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpointPi082FS23.v.hi = N3.frac (-352120116327) 1099511627776 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpointPi082FS23.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpointPi082FS23.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (-1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpointPi082FS22.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpointPi082FS22.c1 = N3.frac (-1) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpointPi082FS22.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpointPi082FS22.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpointPi082FS22.v.lo = N3.frac (-352422143569) 1099511627776 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpointPi082FS22.v.hi = N3.frac (-352422143545) 1099511627776 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpointPi082FS22.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpointPi082FS22.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpointPi082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-151013609 : Rat) / 549755813888) = N3.frac (-151013609) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 22 (pt 0)).lo = ((-151013609 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 22 (pt 0)).lo = N3.frac (-151013609) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-302027217 : Rat) / 1099511627776) = N3.frac (-302027217) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 22 (pt 0)).hi = ((-302027217 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 22 (pt 0)).hi = N3.frac (-302027217) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (-1 : Int) * 1 = (-2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger31 : (-2 : Int) * (-1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge32 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS22.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger31)
  have hInteger33 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge34 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS22.c1) - q11LiteralEndpointPi082FS22.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge32 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger33)
  have hBridge35 : ((2 : Rat) * (-1 : Rat)) = N3.frac (-2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger36 : (-2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge37 : (((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS22.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge35 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger36)
  have hInteger38 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge39 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS22.s1) - q11LiteralEndpointPi082FS22.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger38)
  have hInteger40 : (22 : Nat) + 1 = 23 := by decide +kernel
  have hBridge41 : (23 : Rat) = N3.frac (23) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (23 : Int)
  have hBridge42 : (((22 : Nat) : Rat) + 1) = (23 : Rat) := by exact_mod_cast hInteger40
  have hBridge43 : (((22 : Nat) : Rat) + 1) = N3.frac (23) 1 := hBridge42.trans hBridge41
  have hInteger44 : (23 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge45 : ((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge43 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger44)
  have hInteger46 : 0 < (1 : Int) := by decide +kernel
  have hInteger47 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge48 : q11LiteralEndpointPi082FS22.c1 < (0 : Rat) := by simpa only [hBridge15, hBridge11] using N3.lt hInteger46 hInteger46 hInteger47
  have hInteger49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger50 : (-1 : Int) * (-302027217 : Int) * 1099511627776 = (302027217 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge51 : (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi) = N3.frac (302027217) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger50)
  have hInteger52 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((-352422143569 : Int) * 1099511627776 + (302027217 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (-387160162302862034993152 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpointPi082FS22.v.lo + (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi)) = N3.frac (-387160162302862034993152) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge51).trans (N3.add hInteger49 hInteger49 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (-352120116352 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (-387160162302862034993152 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (-387160162302862034993152 : Int) * 1099511627776 < ((-352120116352 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge58 : (rdn (q11LiteralEndpointPi082FS22.v.lo + (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi))) = N3.frac (-352120116352) 1099511627776 := FourierCross.rdnCert (-352120116352 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (-1 : Int) * (-151013609 : Int) * 549755813888 = (151013609 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge61 : (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo) = N3.frac (151013609) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((-352422143545 : Int) * 549755813888 + (151013609 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (-193580081137687122149376 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpointPi082FS22.v.hi + (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo)) = N3.frac (-193580081137687122149376) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger49 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((-352120116327 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (-193580081137687122149376 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (-193580081137687122149376 : Int) * 1099511627776 ≤ (-352120116327 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpointPi082FS22.v.hi + (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo))) = N3.frac (-352120116327) 1099511627776 := FourierCross.rupCert (-352120116327 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) := by simpa only [hBridge11, hBridge45] using N3.le hInteger46 hInteger46 hInteger69
  have hInteger71 : (0 : Int) * (-151013609 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge24).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpointPi082FS22.d.lo + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpointPi082FS22.d.lo + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-302027217 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge45 hBridge27).trans (N3.mul hInteger28 hInteger49 hInteger49 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpointPi082FS22.d.hi + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger49 hInteger49 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpointPi082FS22.d.hi + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (-1 : Int) * 1 = (-1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpointPi082FS22.c1 = q11LiteralEndpointPi082FS23.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger89 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge90 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS22.c1) - q11LiteralEndpointPi082FS22.c0) = q11LiteralEndpointPi082FS23.c1 := by simpa only [hBridge34, hBridge2] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpointPi082FS22.s1 = q11LiteralEndpointPi082FS23.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (-1 : Rat)) * q11LiteralEndpointPi082FS22.s1) - q11LiteralEndpointPi082FS22.s0) = q11LiteralEndpointPi082FS23.s1 := by simpa only [hBridge39, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (-352120116352 : Int) * 8589934592 = (-2750938409 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rdn (q11LiteralEndpointPi082FS22.v.lo + (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi))) = q11LiteralEndpointPi082FS23.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger49 hInteger94 hInteger95
  have hInteger97 : (-352120116327 : Int) * 1099511627776 = (-352120116327 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rup (q11LiteralEndpointPi082FS22.v.hi + (q11LiteralEndpointPi082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo))) = q11LiteralEndpointPi082FS23.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger49 hInteger49 hInteger97
  have hInteger99 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (rdn (q11LiteralEndpointPi082FS22.d.lo + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo))) = q11LiteralEndpointPi082FS23.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger49 hInteger28 hInteger99
  have hBridge101 : (rup (q11LiteralEndpointPi082FS22.d.hi + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpointPi082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi))) = q11LiteralEndpointPi082FS23.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger49 hInteger28 hInteger99
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge48), if_pos hBridge70]
  exact ⟨hBridge88, hBridge90, hBridge92, hBridge93, hBridge96, hBridge98, hBridge100, hBridge101⟩

end Li2Lean.P0.Q11Data
end
