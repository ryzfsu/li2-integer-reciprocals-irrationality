/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States08_15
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
def q11LiteralEndpoint0082FS16 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((351621936753 : Rat) / 549755813888), ((703243873523 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS16_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 16 = q11LiteralEndpoint0082FS16 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 15 q11LiteralEndpoint0082FS15 q11LiteralEndpoint0082FS16
    q11LiteralEndpoint0082FS15_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS16.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS16.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS16.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS16.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS16.v.lo = N3.frac (351621936753) 549755813888 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS16.v.hi = N3.frac (703243873523) 1099511627776 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS16.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS16.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS15.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS15.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS15.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS15.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS15.v.lo = N3.frac (21976515531) 34359738368 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS15.v.hi = N3.frac (43953031063) 68719476736 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS15.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS15.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS15, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-2311743 : Rat) / 549755813888) = N3.frac (-2311743) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 15 (pt 0)).lo = ((-2311743 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 15 (pt 0)).lo = N3.frac (-2311743) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-4623485 : Rat) / 1099511627776) = N3.frac (-4623485) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 15 (pt 0)).hi = ((-4623485 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 15 (pt 0)).hi = N3.frac (-4623485) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS15.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS15.c1) - q11LiteralEndpoint0082FS15.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS15.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS15.s1) - q11LiteralEndpoint0082FS15.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (15 : Nat) + 1 = 16 := by decide +kernel
  have hBridge40 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (16 : Int)
  have hBridge41 : (((15 : Nat) : Rat) + 1) = (16 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((15 : Nat) : Rat) + 1) = N3.frac (16) 1 := hBridge41.trans hBridge40
  have hInteger43 : (16 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS15.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-2311743 : Int) * 549755813888 = (-2311743 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo) = N3.frac (-2311743) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((21976515531 : Int) * 549755813888 + (-2311743 : Int) * 34359738368) * ((1 * 2 ^ 74 : Nat) : Int) = (12081637751282523439104 : Int) * 34359738368 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS15.v.lo + (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo)) = N3.frac (12081637751282523439104) ((1 * 2 ^ 74 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 74) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (703243873506 : Int) * ((1 * 2 ^ 74 : Nat) : Int) ≤ (12081637751282523439104 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (12081637751282523439104 : Int) * 1099511627776 < ((703243873506 : Int) + 1) * ((1 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18889465931478580854783 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS15.v.lo + (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo))) = N3.frac (703243873506) 1099511627776 := FourierCross.rdnCert (703243873506 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-4623485 : Int) * 1099511627776 = (-4623485 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi) = N3.frac (-4623485) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((43953031063 : Int) * 1099511627776 + (-4623485 : Int) * 68719476736) * ((1 * 2 ^ 76 : Nat) : Int) = (48326551006298324860928 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpoint0082FS15.v.hi + (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi)) = N3.frac (48326551006298324860928) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger59 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((703243873523 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (48326551006298324860928 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger68 : (48326551006298324860928 : Int) * 1099511627776 ≤ (703243873523 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpoint0082FS15.v.hi + (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi))) = N3.frac (703243873523) 1099511627776 := FourierCross.rupCert (703243873523 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger70
  have hInteger72 : (0 : Int) * (-2311743 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralEndpoint0082FS15.d.lo + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger74)
  have hInteger76 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpoint0082FS15.d.lo + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-4623485 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpoint0082FS15.d.hi + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpoint0082FS15.d.hi + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpoint0082FS15.c1 = q11LiteralEndpoint0082FS16.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hBridge90 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS15.c1) - q11LiteralEndpoint0082FS15.c0) = q11LiteralEndpoint0082FS16.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpoint0082FS15.s1 = q11LiteralEndpoint0082FS16.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS15.s1) - q11LiteralEndpoint0082FS15.s0) = q11LiteralEndpoint0082FS16.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (703243873506 : Int) * 549755813888 = (351621936753 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS15.v.lo + (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).lo))) = q11LiteralEndpoint0082FS16.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger48 hInteger94
  have hInteger96 : (703243873523 : Int) * 1099511627776 = (703243873523 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS15.v.hi + (q11LiteralEndpoint0082FS15.c1 * (q11BTab.getD 15 (pt 0)).hi))) = q11LiteralEndpoint0082FS16.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger59 hInteger59 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS15.d.lo + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).lo))) = q11LiteralEndpoint0082FS16.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger59 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS15.d.hi + (((((15 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS15.s1) * (q11BTab.getD 15 (pt 0)).hi))) = q11LiteralEndpoint0082FS16.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger59 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge71]
  exact ⟨hBridge89, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpoint0082FS17 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((351940677943 : Rat) / 549755813888), ((703881355905 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS17_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 17 = q11LiteralEndpoint0082FS17 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 16 q11LiteralEndpoint0082FS16 q11LiteralEndpoint0082FS17
    q11LiteralEndpoint0082FS16_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS17.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS17.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS17.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS17.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS17.v.lo = N3.frac (351940677943) 549755813888 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS17.v.hi = N3.frac (703881355905) 1099511627776 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS17.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS17.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS16.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS16.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS16.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS16.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS16.v.lo = N3.frac (351621936753) 549755813888 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS16.v.hi = N3.frac (703243873523) 1099511627776 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS16.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS16.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS16, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((159370595 : Rat) / 274877906944) = N3.frac (159370595) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 16 (pt 0)).lo = ((159370595 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 16 (pt 0)).lo = N3.frac (159370595) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((318741191 : Rat) / 549755813888) = N3.frac (318741191) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 16 (pt 0)).hi = ((318741191 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 16 (pt 0)).hi = N3.frac (318741191) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS16.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS16.c1) - q11LiteralEndpoint0082FS16.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS16.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS16.s1) - q11LiteralEndpoint0082FS16.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (16 : Nat) + 1 = 17 := by decide +kernel
  have hBridge40 : (17 : Rat) = N3.frac (17) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (17 : Int)
  have hBridge41 : (((16 : Nat) : Rat) + 1) = (17 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((16 : Nat) : Rat) + 1) = N3.frac (17) 1 := hBridge41.trans hBridge40
  have hInteger43 : (17 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS16.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (159370595 : Int) * 274877906944 = (159370595 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo) = N3.frac (159370595) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((351621936753 : Int) * 274877906944 + (159370595 : Int) * 549755813888) * ((1 * 2 ^ 77 : Nat) : Int) = (96740716921424227336192 : Int) * 549755813888 * 274877906944 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS16.v.lo + (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo)) = N3.frac (96740716921424227336192) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (703881355886 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96740716921424227336192 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96740716921424227336192 : Int) * 1099511627776 < ((703881355886 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS16.v.lo + (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo))) = N3.frac (703881355886) 1099511627776 := FourierCross.rdnCert (703881355886 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (318741191 : Int) * 549755813888 = (318741191 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi) = N3.frac (318741191) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((703243873523 : Int) * 549755813888 + (318741191 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (386962867696142269808640 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS16.v.hi + (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi)) = N3.frac (386962867696142269808640) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger51 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((703881355905 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (386962867696142269808640 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (386962867696142269808640 : Int) * 1099511627776 ≤ (703881355905 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS16.v.hi + (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi))) = N3.frac (703881355905) 1099511627776 := FourierCross.rupCert (703881355905 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (159370595 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge72 : (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS16.d.lo + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS16.d.lo + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (318741191 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge80 : (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger79)
  have hInteger81 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS16.d.hi + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger81)
  have hInteger83 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS16.d.hi + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS16.c1 = q11LiteralEndpoint0082FS17.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS16.c1) - q11LiteralEndpoint0082FS16.c0) = q11LiteralEndpoint0082FS17.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS16.s1 = q11LiteralEndpoint0082FS17.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS16.s1) - q11LiteralEndpoint0082FS16.s0) = q11LiteralEndpoint0082FS17.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (703881355886 : Int) * 549755813888 = (351940677943 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS16.v.lo + (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).lo))) = q11LiteralEndpoint0082FS17.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger61 hInteger51 hInteger93
  have hInteger95 : (703881355905 : Int) * 1099511627776 = (703881355905 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS16.v.hi + (q11LiteralEndpoint0082FS16.c1 * (q11BTab.getD 16 (pt 0)).hi))) = q11LiteralEndpoint0082FS17.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger61 hInteger61 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS16.d.lo + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).lo))) = q11LiteralEndpoint0082FS17.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger61 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS16.d.hi + (((((16 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS16.s1) * (q11BTab.getD 16 (pt 0)).hi))) = q11LiteralEndpoint0082FS17.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger61 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS18 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((352332554475 : Rat) / 549755813888), ((352332554485 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS18_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 18 = q11LiteralEndpoint0082FS18 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 17 q11LiteralEndpoint0082FS17 q11LiteralEndpoint0082FS18
    q11LiteralEndpoint0082FS17_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS18.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS18.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS18.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS18.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS18.v.lo = N3.frac (352332554475) 549755813888 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS18.v.hi = N3.frac (352332554485) 549755813888 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS18.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS18.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS17.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS17.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS17.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS17.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS17.v.lo = N3.frac (351940677943) 549755813888 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS17.v.hi = N3.frac (703881355905) 1099511627776 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS17.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS17.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS17, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((97969133 : Rat) / 137438953472) = N3.frac (97969133) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 17 (pt 0)).lo = ((97969133 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 17 (pt 0)).lo = N3.frac (97969133) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((783753065 : Rat) / 1099511627776) = N3.frac (783753065) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 17 (pt 0)).hi = ((783753065 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 17 (pt 0)).hi = N3.frac (783753065) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS17.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS17.c1) - q11LiteralEndpoint0082FS17.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS17.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS17.s1) - q11LiteralEndpoint0082FS17.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (17 : Nat) + 1 = 18 := by decide +kernel
  have hBridge40 : (18 : Rat) = N3.frac (18) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (18 : Int)
  have hBridge41 : (((17 : Nat) : Rat) + 1) = (18 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((17 : Nat) : Rat) + 1) = N3.frac (18) 1 := hBridge41.trans hBridge40
  have hInteger43 : (18 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS17.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (97969133 : Int) * 137438953472 = (97969133 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo) = N3.frac (97969133) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((351940677943 : Int) * 137438953472 + (97969133 : Int) * 549755813888) * ((1 * 2 ^ 76 : Nat) : Int) = (48424217561160430387200 : Int) * 549755813888 * 137438953472 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS17.v.lo + (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo)) = N3.frac (48424217561160430387200) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704665108950 : Int) * ((1 * 2 ^ 76 : Nat) : Int) ≤ (48424217561160430387200 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (48424217561160430387200 : Int) * 1099511627776 < ((704665108950 : Int) + 1) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS17.v.lo + (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo))) = N3.frac (704665108950) 1099511627776 := FourierCross.rdnCert (704665108950 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (783753065 : Int) * 1099511627776 = (783753065 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi) = N3.frac (783753065) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((703881355905 : Int) * 1099511627776 + (783753065 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774787481000557118750720 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS17.v.hi + (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi)) = N3.frac (774787481000557118750720) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704665108970 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774787481000557118750720 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger67 : (774787481000557118750720 : Int) * 1099511627776 ≤ (704665108970 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS17.v.hi + (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi))) = N3.frac (704665108970) 1099511627776 := FourierCross.rupCert (704665108970 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (97969133 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge72 : (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS17.d.lo + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS17.d.lo + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (783753065 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS17.d.hi + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS17.d.hi + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS17.c1 = q11LiteralEndpoint0082FS18.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS17.c1) - q11LiteralEndpoint0082FS17.c0) = q11LiteralEndpoint0082FS18.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS17.s1 = q11LiteralEndpoint0082FS18.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS17.s1) - q11LiteralEndpoint0082FS17.s0) = q11LiteralEndpoint0082FS18.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704665108950 : Int) * 549755813888 = (352332554475 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS17.v.lo + (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).lo))) = q11LiteralEndpoint0082FS18.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger51 hInteger93
  have hInteger95 : (704665108970 : Int) * 549755813888 = (352332554485 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS17.v.hi + (q11LiteralEndpoint0082FS17.c1 * (q11BTab.getD 17 (pt 0)).hi))) = q11LiteralEndpoint0082FS18.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger51 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS17.d.lo + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).lo))) = q11LiteralEndpoint0082FS18.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS17.d.hi + (((((17 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS17.s1) * (q11BTab.getD 17 (pt 0)).hi))) = q11LiteralEndpoint0082FS18.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS19 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((88140900073 : Rat) / 137438953472), ((705127200605 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS19_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 19 = q11LiteralEndpoint0082FS19 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 18 q11LiteralEndpoint0082FS18 q11LiteralEndpoint0082FS19
    q11LiteralEndpoint0082FS18_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS19.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS19.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS19.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS19.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS19.v.lo = N3.frac (88140900073) 137438953472 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS19.v.hi = N3.frac (705127200605) 1099511627776 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS19.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS19.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS18.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS18.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS18.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS18.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS18.v.lo = N3.frac (352332554475) 549755813888 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS18.v.hi = N3.frac (352332554485) 549755813888 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS18.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS18.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS18, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((231045817 : Rat) / 549755813888) = N3.frac (231045817) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 18 (pt 0)).lo = ((231045817 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 18 (pt 0)).lo = N3.frac (231045817) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((462091635 : Rat) / 1099511627776) = N3.frac (462091635) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 18 (pt 0)).hi = ((462091635 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 18 (pt 0)).hi = N3.frac (462091635) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS18.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS18.c1) - q11LiteralEndpoint0082FS18.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS18.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS18.s1) - q11LiteralEndpoint0082FS18.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (18 : Nat) + 1 = 19 := by decide +kernel
  have hBridge40 : (19 : Rat) = N3.frac (19) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (19 : Int)
  have hBridge41 : (((18 : Nat) : Rat) + 1) = (19 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((18 : Nat) : Rat) + 1) = N3.frac (19) 1 := hBridge41.trans hBridge40
  have hInteger43 : (19 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS18.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (231045817 : Int) * 549755813888 = (231045817 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo) = N3.frac (231045817) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((352332554475 : Int) * 549755813888 + (231045817 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (193823889025811974455296 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS18.v.lo + (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo)) = N3.frac (193823889025811974455296) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (705127200584 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193823889025811974455296 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (193823889025811974455296 : Int) * 1099511627776 < ((705127200584 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS18.v.lo + (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo))) = N3.frac (705127200584) 1099511627776 := FourierCross.rdnCert (705127200584 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (462091635 : Int) * 1099511627776 = (462091635 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi) = N3.frac (462091635) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((352332554485 : Int) * 1099511627776 + (462091635 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (387647778063168821002240 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS18.v.hi + (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi)) = N3.frac (387647778063168821002240) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((705127200605 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387647778063168821002240 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger66 : (387647778063168821002240 : Int) * 1099511627776 ≤ (705127200605 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS18.v.hi + (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi))) = N3.frac (705127200605) 1099511627776 := FourierCross.rupCert (705127200605 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (231045817 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS18.d.lo + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS18.d.lo + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (462091635 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS18.d.hi + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS18.d.hi + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS18.c1 = q11LiteralEndpoint0082FS19.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS18.c1) - q11LiteralEndpoint0082FS18.c0) = q11LiteralEndpoint0082FS19.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS18.s1 = q11LiteralEndpoint0082FS19.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS18.s1) - q11LiteralEndpoint0082FS18.s0) = q11LiteralEndpoint0082FS19.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (705127200584 : Int) * 137438953472 = (88140900073 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS18.v.lo + (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).lo))) = q11LiteralEndpoint0082FS19.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger58 hInteger92 hInteger93
  have hInteger95 : (705127200605 : Int) * 1099511627776 = (705127200605 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS18.v.hi + (q11LiteralEndpoint0082FS18.c1 * (q11BTab.getD 18 (pt 0)).hi))) = q11LiteralEndpoint0082FS19.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger58 hInteger58 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS18.d.lo + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).lo))) = q11LiteralEndpoint0082FS19.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger58 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS18.d.hi + (((((18 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS18.s1) * (q11BTab.getD 18 (pt 0)).hi))) = q11LiteralEndpoint0082FS19.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger58 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS20 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((705070393803 : Rat) / 1099511627776), ((705070393825 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS20_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 20 = q11LiteralEndpoint0082FS20 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 19 q11LiteralEndpoint0082FS19 q11LiteralEndpoint0082FS20
    q11LiteralEndpoint0082FS19_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS20.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS20.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS20.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS20.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS20.v.lo = N3.frac (705070393803) 1099511627776 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS20.v.hi = N3.frac (705070393825) 1099511627776 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS20.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS20.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS19.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS19.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS19.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS19.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS19.v.lo = N3.frac (88140900073) 137438953472 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS19.v.hi = N3.frac (705127200605) 1099511627776 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS19.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS19.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS19, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-56806781 : Rat) / 1099511627776) = N3.frac (-56806781) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 19 (pt 0)).lo = ((-56806781 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 19 (pt 0)).lo = N3.frac (-56806781) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-14201695 : Rat) / 274877906944) = N3.frac (-14201695) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 19 (pt 0)).hi = ((-14201695 : Rat) / 274877906944) := by rfl
  have hBridge27 : (q11BTab.getD 19 (pt 0)).hi = N3.frac (-14201695) 274877906944 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS19.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS19.c1) - q11LiteralEndpoint0082FS19.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS19.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS19.s1) - q11LiteralEndpoint0082FS19.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (19 : Nat) + 1 = 20 := by decide +kernel
  have hBridge40 : (20 : Rat) = N3.frac (20) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (20 : Int)
  have hBridge41 : (((19 : Nat) : Rat) + 1) = (20 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((19 : Nat) : Rat) + 1) = N3.frac (20) 1 := hBridge41.trans hBridge40
  have hInteger43 : (20 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS19.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-56806781 : Int) * 1099511627776 = (-56806781 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo) = N3.frac (-56806781) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((88140900073 : Int) * 1099511627776 + (-56806781 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (96904137048375234134016 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS19.v.lo + (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo)) = N3.frac (96904137048375234134016) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (705070393803 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96904137048375234134016 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96904137048375234134016 : Int) * 1099511627776 < ((705070393803 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS19.v.lo + (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo))) = N3.frac (705070393803) 1099511627776 := FourierCross.rdnCert (705070393803 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-14201695 : Int) * 274877906944 = (-14201695 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi) = N3.frac (-14201695) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((705127200605 : Int) * 274877906944 + (-14201695 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (193808274102797782220800 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS19.v.hi + (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi)) = N3.frac (193808274102797782220800) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger48 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((705070393825 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193808274102797782220800 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger67 : (193808274102797782220800 : Int) * 1099511627776 ≤ (705070393825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS19.v.hi + (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi))) = N3.frac (705070393825) 1099511627776 := FourierCross.rupCert (705070393825 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-56806781 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS19.d.lo + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS19.d.lo + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-14201695 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge80 : (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS19.d.hi + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 274877906944 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 274877906944 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS19.d.hi + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS19.c1 = q11LiteralEndpoint0082FS20.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS19.c1) - q11LiteralEndpoint0082FS19.c0) = q11LiteralEndpoint0082FS20.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS19.s1 = q11LiteralEndpoint0082FS20.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS19.s1) - q11LiteralEndpoint0082FS19.s0) = q11LiteralEndpoint0082FS20.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (705070393803 : Int) * 1099511627776 = (705070393803 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS19.v.lo + (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).lo))) = q11LiteralEndpoint0082FS20.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger93
  have hInteger95 : (705070393825 : Int) * 1099511627776 = (705070393825 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS19.v.hi + (q11LiteralEndpoint0082FS19.c1 * (q11BTab.getD 19 (pt 0)).hi))) = q11LiteralEndpoint0082FS20.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS19.d.lo + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).lo))) = q11LiteralEndpoint0082FS20.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS19.d.hi + (((((19 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS19.s1) * (q11BTab.getD 19 (pt 0)).hi))) = q11LiteralEndpoint0082FS20.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS21 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((88077321635 : Rat) / 137438953472), ((704618573103 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS21_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 21 = q11LiteralEndpoint0082FS21 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 20 q11LiteralEndpoint0082FS20 q11LiteralEndpoint0082FS21
    q11LiteralEndpoint0082FS20_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS21.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS21.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS21.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS21.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS21.v.lo = N3.frac (88077321635) 137438953472 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS21.v.hi = N3.frac (704618573103) 1099511627776 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS21.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS21.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS20.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS20.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS20.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS20.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS20.v.lo = N3.frac (705070393803) 1099511627776 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS20.v.hi = N3.frac (705070393825) 1099511627776 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS20.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS20.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS20, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-451820723 : Rat) / 1099511627776) = N3.frac (-451820723) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 20 (pt 0)).lo = ((-451820723 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 20 (pt 0)).lo = N3.frac (-451820723) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-225910361 : Rat) / 549755813888) = N3.frac (-225910361) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 20 (pt 0)).hi = ((-225910361 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 20 (pt 0)).hi = N3.frac (-225910361) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS20.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS20.c1) - q11LiteralEndpoint0082FS20.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS20.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS20.s1) - q11LiteralEndpoint0082FS20.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (20 : Nat) + 1 = 21 := by decide +kernel
  have hBridge40 : (21 : Rat) = N3.frac (21) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (21 : Int)
  have hBridge41 : (((20 : Nat) : Rat) + 1) = (21 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((20 : Nat) : Rat) + 1) = N3.frac (21) 1 := hBridge41.trans hBridge40
  have hInteger43 : (21 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS20.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-451820723 : Int) * 1099511627776 = (-451820723 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo) = N3.frac (-451820723) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((705070393803 : Int) * 1099511627776 + (-451820723 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774736314248393213870080 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS20.v.lo + (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo)) = N3.frac (774736314248393213870080) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704618573080 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774736314248393213870080 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774736314248393213870080 : Int) * 1099511627776 < ((704618573080 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS20.v.lo + (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo))) = N3.frac (704618573080) 1099511627776 := FourierCross.rdnCert (704618573080 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-225910361 : Int) * 549755813888 = (-225910361 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi) = N3.frac (-225910361) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((705070393825 : Int) * 549755813888 + (-225910361 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387368157136840990654464 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS20.v.hi + (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi)) = N3.frac (387368157136840990654464) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704618573103 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387368157136840990654464 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger66 : (387368157136840990654464 : Int) * 1099511627776 ≤ (704618573103 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS20.v.hi + (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi))) = N3.frac (704618573103) 1099511627776 := FourierCross.rupCert (704618573103 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-451820723 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS20.d.lo + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS20.d.lo + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-225910361 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS20.d.hi + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS20.d.hi + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS20.c1 = q11LiteralEndpoint0082FS21.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS20.c1) - q11LiteralEndpoint0082FS20.c0) = q11LiteralEndpoint0082FS21.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS20.s1 = q11LiteralEndpoint0082FS21.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS20.s1) - q11LiteralEndpoint0082FS20.s0) = q11LiteralEndpoint0082FS21.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704618573080 : Int) * 137438953472 = (88077321635 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS20.v.lo + (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).lo))) = q11LiteralEndpoint0082FS21.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger92 hInteger93
  have hInteger95 : (704618573103 : Int) * 1099511627776 = (704618573103 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS20.v.hi + (q11LiteralEndpoint0082FS20.c1 * (q11BTab.getD 20 (pt 0)).hi))) = q11LiteralEndpoint0082FS21.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS20.d.lo + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).lo))) = q11LiteralEndpoint0082FS21.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS20.d.hi + (((((20 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS20.s1) * (q11BTab.getD 20 (pt 0)).hi))) = q11LiteralEndpoint0082FS21.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS22 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((44005559507 : Rat) / 68719476736), ((88011119017 : Rat) / 137438953472)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS22_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 22 = q11LiteralEndpoint0082FS22 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 21 q11LiteralEndpoint0082FS21 q11LiteralEndpoint0082FS22
    q11LiteralEndpoint0082FS21_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS22.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS22.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS22.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS22.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS22.v.lo = N3.frac (44005559507) 68719476736 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS22.v.hi = N3.frac (88011119017) 137438953472 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS22.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS22.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS21.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS21.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS21.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS21.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS21.v.lo = N3.frac (88077321635) 137438953472 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS21.v.hi = N3.frac (704618573103) 1099511627776 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS21.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS21.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS21, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-66202621 : Rat) / 137438953472) = N3.frac (-66202621) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 21 (pt 0)).lo = ((-66202621 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 21 (pt 0)).lo = N3.frac (-66202621) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((-529620967 : Rat) / 1099511627776) = N3.frac (-529620967) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 21 (pt 0)).hi = ((-529620967 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 21 (pt 0)).hi = N3.frac (-529620967) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS21.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS21.c1) - q11LiteralEndpoint0082FS21.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS21.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS21.s1) - q11LiteralEndpoint0082FS21.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (21 : Nat) + 1 = 22 := by decide +kernel
  have hBridge40 : (22 : Rat) = N3.frac (22) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (22 : Int)
  have hBridge41 : (((21 : Nat) : Rat) + 1) = (22 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((21 : Nat) : Rat) + 1) = N3.frac (22) 1 := hBridge41.trans hBridge40
  have hInteger43 : (22 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS21.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-66202621 : Int) * 137438953472 = (-66202621 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo) = N3.frac (-66202621) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((88077321635 : Int) * 137438953472 + (-66202621 : Int) * 137438953472) * ((1 * 2 ^ 74 : Nat) : Int) = (12096156091183800516608 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS21.v.lo + (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo)) = N3.frac (12096156091183800516608) ((1 * 2 ^ 74 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 74) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704088952112 : Int) * ((1 * 2 ^ 74 : Nat) : Int) ≤ (12096156091183800516608 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (12096156091183800516608 : Int) * 1099511627776 < ((704088952112 : Int) + 1) * ((1 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18889465931478580854783 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS21.v.lo + (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo))) = N3.frac (704088952112) 1099511627776 := FourierCross.rdnCert (704088952112 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-529620967 : Int) * 1099511627776 = (-529620967 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi) = N3.frac (-529620967) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704618573103 : Int) * 1099511627776 + (-529620967 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774153989862151512129536 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS21.v.hi + (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi)) = N3.frac (774153989862151512129536) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger58 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704088952136 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774153989862151512129536 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774153989862151512129536 : Int) * 1099511627776 ≤ (704088952136 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS21.v.hi + (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi))) = N3.frac (704088952136) 1099511627776 := FourierCross.rupCert (704088952136 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-66202621 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge71 : (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS21.d.lo + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS21.d.lo + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-529620967 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS21.d.hi + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS21.d.hi + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS21.c1 = q11LiteralEndpoint0082FS22.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS21.c1) - q11LiteralEndpoint0082FS21.c0) = q11LiteralEndpoint0082FS22.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS21.s1 = q11LiteralEndpoint0082FS22.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS21.s1) - q11LiteralEndpoint0082FS21.s0) = q11LiteralEndpoint0082FS22.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704088952112 : Int) * 68719476736 = (44005559507 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS21.v.lo + (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).lo))) = q11LiteralEndpoint0082FS22.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger58 hInteger92 hInteger93
  have hInteger95 : (704088952136 : Int) * 137438953472 = (88011119017 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS21.v.hi + (q11LiteralEndpoint0082FS21.c1 * (q11BTab.getD 21 (pt 0)).hi))) = q11LiteralEndpoint0082FS22.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger58 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS21.d.lo + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).lo))) = q11LiteralEndpoint0082FS22.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger58 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS21.d.hi + (((((21 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS21.s1) * (q11BTab.getD 21 (pt 0)).hi))) = q11LiteralEndpoint0082FS22.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger58 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS23 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((351893462447 : Rat) / 549755813888), ((703786924919 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS23_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 23 = q11LiteralEndpoint0082FS23 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 22 q11LiteralEndpoint0082FS22 q11LiteralEndpoint0082FS23
    q11LiteralEndpoint0082FS22_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS23.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS23.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS23.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS23.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS23.v.lo = N3.frac (351893462447) 549755813888 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS23.v.hi = N3.frac (703786924919) 1099511627776 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS23.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS23.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS23, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS22.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS22.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS22.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS22.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS22.v.lo = N3.frac (44005559507) 68719476736 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS22.v.hi = N3.frac (88011119017) 137438953472 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS22.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS22.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS22, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-151013609 : Rat) / 549755813888) = N3.frac (-151013609) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 22 (pt 0)).lo = ((-151013609 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 22 (pt 0)).lo = N3.frac (-151013609) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-302027217 : Rat) / 1099511627776) = N3.frac (-302027217) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 22 (pt 0)).hi = ((-302027217 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 22 (pt 0)).hi = N3.frac (-302027217) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS22.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS22.c1) - q11LiteralEndpoint0082FS22.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS22.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS22.s1) - q11LiteralEndpoint0082FS22.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (22 : Nat) + 1 = 23 := by decide +kernel
  have hBridge40 : (23 : Rat) = N3.frac (23) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (23 : Int)
  have hBridge41 : (((22 : Nat) : Rat) + 1) = (23 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((22 : Nat) : Rat) + 1) = N3.frac (23) 1 := hBridge41.trans hBridge40
  have hInteger43 : (23 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS22.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-151013609 : Int) * 549755813888 = (-151013609 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo) = N3.frac (-151013609) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 75 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((44005559507 : Int) * 549755813888 + (-151013609 : Int) * 68719476736) * ((1 * 2 ^ 75 : Nat) : Int) = (24181934606177106132992 : Int) * 68719476736 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS22.v.lo + (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo)) = N3.frac (24181934606177106132992) ((1 * 2 ^ 75 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 75) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (703786924894 : Int) * ((1 * 2 ^ 75 : Nat) : Int) ≤ (24181934606177106132992 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (24181934606177106132992 : Int) * 1099511627776 < ((703786924894 : Int) + 1) * ((1 * 2 ^ 75 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37778931862957161709567 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS22.v.lo + (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo))) = N3.frac (703786924894) 1099511627776 := FourierCross.rdnCert (703786924894 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-302027217 : Int) * 1099511627776 = (-302027217 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi) = N3.frac (-302027217) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger63 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger64 : ((88011119017 : Int) * 1099511627776 + (-302027217 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (96727738428144398368768 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge65 : (q11LiteralEndpoint0082FS22.v.hi + (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi)) = N3.frac (96727738428144398368768) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger62 hInteger59 hInteger63 hInteger64)
  have hInteger66 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger67 : ((703786924919 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (96727738428144398368768 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger68 : (96727738428144398368768 : Int) * 1099511627776 ≤ (703786924919 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge69 : (rup (q11LiteralEndpoint0082FS22.v.hi + (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi))) = N3.frac (703786924919) 1099511627776 := FourierCross.rupCert (703786924919 : Int) hInteger66 hBridge65 hInteger67 hInteger68
  have hInteger70 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge71 : (0 : Rat) ≤ ((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger70
  have hInteger72 : (0 : Int) * (-151013609 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralEndpoint0082FS22.d.lo + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge73).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger74)
  have hInteger76 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger77 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger78 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge79 : (rdn (q11LiteralEndpoint0082FS22.d.lo + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger76 hBridge75 hInteger77 hInteger78
  have hInteger80 : (0 : Int) * (-302027217 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger80)
  have hInteger82 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge83 : (q11LiteralEndpoint0082FS22.d.hi + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge81).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger82)
  have hInteger84 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger85 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger86 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge87 : (rup (q11LiteralEndpoint0082FS22.d.hi + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger84 hBridge83 hInteger85 hInteger86
  have hInteger88 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge89 : q11LiteralEndpoint0082FS22.c1 = q11LiteralEndpoint0082FS23.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger88
  have hBridge90 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS22.c1) - q11LiteralEndpoint0082FS22.c0) = q11LiteralEndpoint0082FS23.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger88
  have hInteger91 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge92 : q11LiteralEndpoint0082FS22.s1 = q11LiteralEndpoint0082FS23.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger91
  have hBridge93 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS22.s1) - q11LiteralEndpoint0082FS22.s0) = q11LiteralEndpoint0082FS23.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger91
  have hInteger94 : (703786924894 : Int) * 549755813888 = (351893462447 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS22.v.lo + (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).lo))) = q11LiteralEndpoint0082FS23.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger48 hInteger94
  have hInteger96 : (703786924919 : Int) * 1099511627776 = (703786924919 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS22.v.hi + (q11LiteralEndpoint0082FS22.c1 * (q11BTab.getD 22 (pt 0)).hi))) = q11LiteralEndpoint0082FS23.v.hi := by simpa only [hBridge69, hBridge6] using N3.eq hInteger59 hInteger59 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS22.d.lo + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).lo))) = q11LiteralEndpoint0082FS23.d.lo := by simpa only [hBridge79, hBridge7] using N3.eq hInteger59 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS22.d.hi + (((((22 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS22.s1) * (q11BTab.getD 22 (pt 0)).hi))) = q11LiteralEndpoint0082FS23.d.hi := by simpa only [hBridge87, hBridge8] using N3.eq hInteger59 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge71]
  exact ⟨hBridge89, hBridge90, hBridge92, hBridge93, hBridge95, hBridge97, hBridge99, hBridge100⟩

end Li2Lean.P0.Q11Data
end
