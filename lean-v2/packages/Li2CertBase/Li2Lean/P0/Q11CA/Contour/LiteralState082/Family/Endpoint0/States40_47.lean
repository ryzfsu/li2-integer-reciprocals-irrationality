/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States32_39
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
def q11LiteralEndpoint0082FS40 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704242920531 : Rat) / 1099511627776), ((352121460287 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS40_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 40 = q11LiteralEndpoint0082FS40 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 39 q11LiteralEndpoint0082FS39 q11LiteralEndpoint0082FS40
    q11LiteralEndpoint0082FS39_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS40.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS40.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS40.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS40.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS40.v.lo = N3.frac (704242920531) 1099511627776 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS40.v.hi = N3.frac (352121460287) 549755813888 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS40.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS40.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS39.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS39.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS39.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS39.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS39.v.lo = N3.frac (704255331141) 1099511627776 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS39.v.hi = N3.frac (704255331183) 1099511627776 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS39.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS39.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-6205305 : Rat) / 549755813888) = N3.frac (-6205305) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 39 (pt 0)).lo = ((-6205305 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 39 (pt 0)).lo = N3.frac (-6205305) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-12410609 : Rat) / 1099511627776) = N3.frac (-12410609) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 39 (pt 0)).hi = ((-12410609 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 39 (pt 0)).hi = N3.frac (-12410609) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS39.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS39.c1) - q11LiteralEndpoint0082FS39.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS39.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS39.s1) - q11LiteralEndpoint0082FS39.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (39 : Nat) + 1 = 40 := by decide +kernel
  have hBridge40 : (40 : Rat) = N3.frac (40) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (40 : Int)
  have hBridge41 : (((39 : Nat) : Rat) + 1) = (40 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((39 : Nat) : Rat) + 1) = N3.frac (40) 1 := hBridge41.trans hBridge40
  have hInteger43 : (40 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS39.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-6205305 : Int) * 549755813888 = (-6205305 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo) = N3.frac (-6205305) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((704255331141 : Int) * 549755813888 + (-6205305 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387161639951382010134528 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS39.v.lo + (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo)) = N3.frac (387161639951382010134528) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704242920531 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387161639951382010134528 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387161639951382010134528 : Int) * 1099511627776 < ((704242920531 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS39.v.lo + (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo))) = N3.frac (704242920531) 1099511627776 := FourierCross.rdnCert (704242920531 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (-12410609 : Int) * 1099511627776 = (-12410609 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi) = N3.frac (-12410609) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704255331183 : Int) * 1099511627776 + (-12410609 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774323279950043020263424 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS39.v.hi + (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi)) = N3.frac (774323279950043020263424) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704242920574 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774323279950043020263424 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774323279950043020263424 : Int) * 1099511627776 ≤ (704242920574 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS39.v.hi + (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi))) = N3.frac (704242920574) 1099511627776 := FourierCross.rupCert (704242920574 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-6205305 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS39.d.lo + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS39.d.lo + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-12410609 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS39.d.hi + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS39.d.hi + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS39.c1 = q11LiteralEndpoint0082FS40.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS39.c1) - q11LiteralEndpoint0082FS39.c0) = q11LiteralEndpoint0082FS40.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS39.s1 = q11LiteralEndpoint0082FS40.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS39.s1) - q11LiteralEndpoint0082FS39.s0) = q11LiteralEndpoint0082FS40.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (704242920531 : Int) * 1099511627776 = (704242920531 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS39.v.lo + (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).lo))) = q11LiteralEndpoint0082FS40.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (704242920574 : Int) * 549755813888 = (352121460287 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup (q11LiteralEndpoint0082FS39.v.hi + (q11LiteralEndpoint0082FS39.c1 * (q11BTab.getD 39 (pt 0)).hi))) = q11LiteralEndpoint0082FS40.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger48 hInteger94
  have hInteger96 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rdn (q11LiteralEndpoint0082FS39.d.lo + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).lo))) = q11LiteralEndpoint0082FS40.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger96
  have hBridge98 : (rup (q11LiteralEndpoint0082FS39.d.hi + (((((39 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS39.s1) * (q11BTab.getD 39 (pt 0)).hi))) = q11LiteralEndpoint0082FS40.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger96
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge95, hBridge97, hBridge98⟩
def q11LiteralEndpoint0082FS41 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((88036881601 : Rat) / 137438953472), ((176073763213 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS41_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 41 = q11LiteralEndpoint0082FS41 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 40 q11LiteralEndpoint0082FS40 q11LiteralEndpoint0082FS41
    q11LiteralEndpoint0082FS40_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS41.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS41.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS41.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS41.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS41.v.lo = N3.frac (88036881601) 137438953472 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS41.v.hi = N3.frac (176073763213) 274877906944 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS41.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS41.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS40.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS40.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS40.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS40.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS40.v.lo = N3.frac (704242920531) 1099511627776 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS40.v.hi = N3.frac (352121460287) 549755813888 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS40.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS40.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS40, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((52132277 : Rat) / 1099511627776) = N3.frac (52132277) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 40 (pt 0)).lo = ((52132277 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 40 (pt 0)).lo = N3.frac (52132277) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((26066139 : Rat) / 549755813888) = N3.frac (26066139) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 40 (pt 0)).hi = ((26066139 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 40 (pt 0)).hi = N3.frac (26066139) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS40.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS40.c1) - q11LiteralEndpoint0082FS40.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS40.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS40.s1) - q11LiteralEndpoint0082FS40.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (40 : Nat) + 1 = 41 := by decide +kernel
  have hBridge40 : (41 : Rat) = N3.frac (41) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (41 : Int)
  have hBridge41 : (((40 : Nat) : Rat) + 1) = (41 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((40 : Nat) : Rat) + 1) = N3.frac (41) 1 := hBridge41.trans hBridge40
  have hInteger43 : (41 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS40.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (52132277 : Int) * 1099511627776 = (52132277 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo) = N3.frac (52132277) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704242920531 : Int) * 1099511627776 + (52132277 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774380599947507959595008 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS40.v.lo + (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo)) = N3.frac (774380599947507959595008) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704295052808 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774380599947507959595008 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774380599947507959595008 : Int) * 1099511627776 < ((704295052808 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS40.v.lo + (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo))) = N3.frac (704295052808) 1099511627776 := FourierCross.rdnCert (704295052808 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (26066139 : Int) * 549755813888 = (26066139 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi) = N3.frac (26066139) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((352121460287 : Int) * 549755813888 + (26066139 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (193595149998971617804288 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS40.v.hi + (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi)) = N3.frac (193595149998971617804288) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger58 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704295052852 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193595149998971617804288 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger66 : (193595149998971617804288 : Int) * 1099511627776 ≤ (704295052852 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS40.v.hi + (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi))) = N3.frac (704295052852) 1099511627776 := FourierCross.rupCert (704295052852 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (52132277 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS40.d.lo + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS40.d.lo + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (26066139 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS40.d.hi + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS40.d.hi + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS40.c1 = q11LiteralEndpoint0082FS41.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS40.c1) - q11LiteralEndpoint0082FS40.c0) = q11LiteralEndpoint0082FS41.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS40.s1 = q11LiteralEndpoint0082FS41.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS40.s1) - q11LiteralEndpoint0082FS40.s0) = q11LiteralEndpoint0082FS41.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704295052808 : Int) * 137438953472 = (88036881601 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS40.v.lo + (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).lo))) = q11LiteralEndpoint0082FS41.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger92 hInteger93
  have hInteger95 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger96 : (704295052852 : Int) * 274877906944 = (176073763213 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS40.v.hi + (q11LiteralEndpoint0082FS40.c1 * (q11BTab.getD 40 (pt 0)).hi))) = q11LiteralEndpoint0082FS41.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger95 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS40.d.lo + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).lo))) = q11LiteralEndpoint0082FS41.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS40.d.hi + (((((40 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS40.s1) * (q11BTab.getD 40 (pt 0)).hi))) = q11LiteralEndpoint0082FS41.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger48 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpoint0082FS42 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704366976643 : Rat) / 1099511627776), ((44022936043 : Rat) / 68719476736)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS42_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 42 = q11LiteralEndpoint0082FS42 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 41 q11LiteralEndpoint0082FS41 q11LiteralEndpoint0082FS42
    q11LiteralEndpoint0082FS41_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS42.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS42.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS42.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS42.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS42.v.lo = N3.frac (704366976643) 1099511627776 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS42.v.hi = N3.frac (44022936043) 68719476736 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS42.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS42.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS41.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS41.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS41.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS41.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS41.v.lo = N3.frac (88036881601) 137438953472 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS41.v.hi = N3.frac (176073763213) 274877906944 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS41.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS41.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS41, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((71923835 : Rat) / 1099511627776) = N3.frac (71923835) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 41 (pt 0)).lo = ((71923835 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 41 (pt 0)).lo = N3.frac (71923835) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((17980959 : Rat) / 274877906944) = N3.frac (17980959) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 41 (pt 0)).hi = ((17980959 : Rat) / 274877906944) := by rfl
  have hBridge27 : (q11BTab.getD 41 (pt 0)).hi = N3.frac (17980959) 274877906944 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS41.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS41.c1) - q11LiteralEndpoint0082FS41.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS41.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS41.s1) - q11LiteralEndpoint0082FS41.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (41 : Nat) + 1 = 42 := by decide +kernel
  have hBridge40 : (42 : Rat) = N3.frac (42) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (42 : Int)
  have hBridge41 : (((41 : Nat) : Rat) + 1) = (42 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((41 : Nat) : Rat) + 1) = N3.frac (42) 1 := hBridge41.trans hBridge40
  have hInteger43 : (42 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS41.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (71923835 : Int) * 1099511627776 = (71923835 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo) = N3.frac (71923835) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((88036881601 : Int) * 1099511627776 + (71923835 : Int) * 137438953472) * ((1 * 2 ^ 77 : Nat) : Int) = (96807460130050587754496 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS41.v.lo + (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo)) = N3.frac (96807460130050587754496) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704366976643 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96807460130050587754496 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96807460130050587754496 : Int) * 1099511627776 < ((704366976643 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS41.v.lo + (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo))) = N3.frac (704366976643) 1099511627776 := FourierCross.rdnCert (704366976643 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (17980959 : Int) * 274877906944 = (17980959 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi) = N3.frac (17980959) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((176073763213 : Int) * 274877906944 + (17980959 : Int) * 274877906944) * ((1 * 2 ^ 76 : Nat) : Int) = (48403730068117670330368 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS41.v.hi + (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi)) = N3.frac (48403730068117670330368) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger59 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704366976688 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (48403730068117670330368 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger67 : (48403730068117670330368 : Int) * 1099511627776 ≤ (704366976688 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS41.v.hi + (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi))) = N3.frac (704366976688) 1099511627776 := FourierCross.rupCert (704366976688 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (71923835 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS41.d.lo + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS41.d.lo + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (17980959 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge80 : (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS41.d.hi + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 274877906944 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 274877906944 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS41.d.hi + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS41.c1 = q11LiteralEndpoint0082FS42.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS41.c1) - q11LiteralEndpoint0082FS41.c0) = q11LiteralEndpoint0082FS42.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS41.s1 = q11LiteralEndpoint0082FS42.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS41.s1) - q11LiteralEndpoint0082FS41.s0) = q11LiteralEndpoint0082FS42.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704366976643 : Int) * 1099511627776 = (704366976643 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS41.v.lo + (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).lo))) = q11LiteralEndpoint0082FS42.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger93
  have hInteger95 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger96 : (704366976688 : Int) * 68719476736 = (44022936043 : Int) * 1099511627776 := by decide +kernel
  have hBridge97 : (rup (q11LiteralEndpoint0082FS41.v.hi + (q11LiteralEndpoint0082FS41.c1 * (q11BTab.getD 41 (pt 0)).hi))) = q11LiteralEndpoint0082FS42.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger95 hInteger96
  have hInteger98 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge99 : (rdn (q11LiteralEndpoint0082FS41.d.lo + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).lo))) = q11LiteralEndpoint0082FS42.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger98
  have hBridge100 : (rup (q11LiteralEndpoint0082FS41.d.hi + (((((41 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS41.s1) * (q11BTab.getD 41 (pt 0)).hi))) = q11LiteralEndpoint0082FS42.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger98
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge97, hBridge99, hBridge100⟩
def q11LiteralEndpoint0082FS43 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((352207130103 : Rat) / 549755813888), ((704414260253 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS43_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 43 = q11LiteralEndpoint0082FS43 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 42 q11LiteralEndpoint0082FS42 q11LiteralEndpoint0082FS43
    q11LiteralEndpoint0082FS42_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS43.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS43.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS43.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS43.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS43.v.lo = N3.frac (352207130103) 549755813888 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS43.v.hi = N3.frac (704414260253) 1099511627776 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS43.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS43.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS42.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS42.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS42.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS42.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS42.v.lo = N3.frac (704366976643) 1099511627776 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS42.v.hi = N3.frac (44022936043) 68719476736 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS42.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS42.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS42, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((47283563 : Rat) / 1099511627776) = N3.frac (47283563) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 42 (pt 0)).lo = ((47283563 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 42 (pt 0)).lo = N3.frac (47283563) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((47283565 : Rat) / 1099511627776) = N3.frac (47283565) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 42 (pt 0)).hi = ((47283565 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 42 (pt 0)).hi = N3.frac (47283565) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS42.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS42.c1) - q11LiteralEndpoint0082FS42.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS42.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS42.s1) - q11LiteralEndpoint0082FS42.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (42 : Nat) + 1 = 43 := by decide +kernel
  have hBridge40 : (43 : Rat) = N3.frac (43) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (43 : Int)
  have hBridge41 : (((42 : Nat) : Rat) + 1) = (43 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((42 : Nat) : Rat) + 1) = N3.frac (43) 1 := hBridge41.trans hBridge40
  have hInteger43 : (43 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS42.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (47283563 : Int) * 1099511627776 = (47283563 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo) = N3.frac (47283563) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704366976643 : Int) * 1099511627776 + (47283563 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774511669867725881081856 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS42.v.lo + (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo)) = N3.frac (774511669867725881081856) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704414260206 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774511669867725881081856 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774511669867725881081856 : Int) * 1099511627776 < ((704414260206 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS42.v.lo + (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo))) = N3.frac (704414260206) 1099511627776 := FourierCross.rdnCert (704414260206 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (1 : Int) * (47283565 : Int) * 1099511627776 = (47283565 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge59 : (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi) = N3.frac (47283565) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger58)
  have hInteger60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInteger61 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((44022936043 : Int) * 1099511627776 + (47283565 : Int) * 68719476736) * ((1 * 2 ^ 76 : Nat) : Int) = (48406979369962682974208 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS42.v.hi + (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi)) = N3.frac (48406979369962682974208) ((1 * 2 ^ 76 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge59).trans (N3.add hInteger60 hInteger48 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 76) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704414260253 : Int) - 1) * ((1 * 2 ^ 76 : Nat) : Int) < (48406979369962682974208 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75557863725914323419135 rfl
  have hInteger66 : (48406979369962682974208 : Int) * 1099511627776 ≤ (704414260253 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS42.v.hi + (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi))) = N3.frac (704414260253) 1099511627776 := FourierCross.rupCert (704414260253 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (47283563 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS42.d.lo + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS42.d.lo + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (47283565 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger78)
  have hBridge80 : (q11LiteralEndpoint0082FS42.d.hi + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger81 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge82 : (rup (q11LiteralEndpoint0082FS42.d.hi + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger74 hBridge80 hInteger81 hInteger75
  have hInteger83 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge84 : q11LiteralEndpoint0082FS42.c1 = q11LiteralEndpoint0082FS43.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger83
  have hBridge85 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS42.c1) - q11LiteralEndpoint0082FS42.c0) = q11LiteralEndpoint0082FS43.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger83
  have hInteger86 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS42.s1 = q11LiteralEndpoint0082FS43.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS42.s1) - q11LiteralEndpoint0082FS42.s0) = q11LiteralEndpoint0082FS43.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger90 : (704414260206 : Int) * 549755813888 = (352207130103 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpoint0082FS42.v.lo + (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).lo))) = q11LiteralEndpoint0082FS43.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger89 hInteger90
  have hInteger92 : (704414260253 : Int) * 1099511627776 = (704414260253 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS42.v.hi + (q11LiteralEndpoint0082FS42.c1 * (q11BTab.getD 42 (pt 0)).hi))) = q11LiteralEndpoint0082FS43.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger48 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS42.d.lo + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).lo))) = q11LiteralEndpoint0082FS43.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS42.d.hi + (((((42 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS42.s1) * (q11BTab.getD 42 (pt 0)).hi))) = q11LiteralEndpoint0082FS43.d.hi := by simpa only [hBridge82, hBridge8] using N3.eq hInteger48 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge84, hBridge85, hBridge87, hBridge88, hBridge91, hBridge93, hBridge95, hBridge96⟩
def q11LiteralEndpoint0082FS44 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((176104678037 : Rat) / 274877906944), ((176104678049 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS44_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 44 = q11LiteralEndpoint0082FS44 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 43 q11LiteralEndpoint0082FS43 q11LiteralEndpoint0082FS44
    q11LiteralEndpoint0082FS43_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS44.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS44.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS44.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS44.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS44.v.lo = N3.frac (176104678037) 274877906944 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS44.v.hi = N3.frac (176104678049) 274877906944 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS44.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS44.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS43.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS43.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS43.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS43.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS43.v.lo = N3.frac (352207130103) 549755813888 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS43.v.hi = N3.frac (704414260253) 1099511627776 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS43.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS43.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS43, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((2225971 : Rat) / 549755813888) = N3.frac (2225971) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 43 (pt 0)).lo = ((2225971 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 43 (pt 0)).lo = N3.frac (2225971) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((4451943 : Rat) / 1099511627776) = N3.frac (4451943) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 43 (pt 0)).hi = ((4451943 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 43 (pt 0)).hi = N3.frac (4451943) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS43.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS43.c1) - q11LiteralEndpoint0082FS43.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS43.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS43.s1) - q11LiteralEndpoint0082FS43.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (43 : Nat) + 1 = 44 := by decide +kernel
  have hBridge40 : (44 : Rat) = N3.frac (44) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (44 : Int)
  have hBridge41 : (((43 : Nat) : Rat) + 1) = (44 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((43 : Nat) : Rat) + 1) = N3.frac (44) 1 := hBridge41.trans hBridge40
  have hInteger43 : (44 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS43.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (2225971 : Int) * 549755813888 = (2225971 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo) = N3.frac (2225971) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((352207130103 : Int) * 549755813888 + (2225971 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (193629141207430266355712 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS43.v.lo + (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo)) = N3.frac (193629141207430266355712) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704418712148 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193629141207430266355712 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (193629141207430266355712 : Int) * 1099511627776 < ((704418712148 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS43.v.lo + (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo))) = N3.frac (704418712148) 1099511627776 := FourierCross.rdnCert (704418712148 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (4451943 : Int) * 1099511627776 = (4451943 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi) = N3.frac (4451943) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704414260253 : Int) * 1099511627776 + (4451943 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774516564882497623556096 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS43.v.hi + (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi)) = N3.frac (774516564882497623556096) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger58 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704418712196 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774516564882497623556096 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774516564882497623556096 : Int) * 1099511627776 ≤ (704418712196 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS43.v.hi + (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi))) = N3.frac (704418712196) 1099511627776 := FourierCross.rupCert (704418712196 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (2225971 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge71 : (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS43.d.lo + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS43.d.lo + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (4451943 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS43.d.hi + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS43.d.hi + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS43.c1 = q11LiteralEndpoint0082FS44.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS43.c1) - q11LiteralEndpoint0082FS43.c0) = q11LiteralEndpoint0082FS44.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS43.s1 = q11LiteralEndpoint0082FS44.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS43.s1) - q11LiteralEndpoint0082FS43.s0) = q11LiteralEndpoint0082FS44.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704418712148 : Int) * 274877906944 = (176104678037 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS43.v.lo + (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).lo))) = q11LiteralEndpoint0082FS44.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger58 hInteger92 hInteger93
  have hInteger95 : (704418712196 : Int) * 274877906944 = (176104678049 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS43.v.hi + (q11LiteralEndpoint0082FS43.c1 * (q11BTab.getD 43 (pt 0)).hi))) = q11LiteralEndpoint0082FS44.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger58 hInteger92 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS43.d.lo + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).lo))) = q11LiteralEndpoint0082FS44.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger58 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS43.d.hi + (((((43 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS43.s1) * (q11BTab.getD 43 (pt 0)).hi))) = q11LiteralEndpoint0082FS44.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger58 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS45 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((176098174525 : Rat) / 274877906944), ((704392698149 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS45_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 45 = q11LiteralEndpoint0082FS45 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 44 q11LiteralEndpoint0082FS44 q11LiteralEndpoint0082FS45
    q11LiteralEndpoint0082FS44_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS45.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS45.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS45.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS45.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS45.v.lo = N3.frac (176098174525) 274877906944 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS45.v.hi = N3.frac (704392698149) 1099511627776 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS45.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS45.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS44.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS44.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS44.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS44.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS44.v.lo = N3.frac (176104678037) 274877906944 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS44.v.hi = N3.frac (176104678049) 274877906944 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS44.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS44.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS44, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-812939 : Rat) / 34359738368) = N3.frac (-812939) 34359738368 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 44 (pt 0)).lo = ((-812939 : Rat) / 34359738368) := by rfl
  have hBridge24 : (q11BTab.getD 44 (pt 0)).lo = N3.frac (-812939) 34359738368 := hBridge23.trans hBridge22
  have hBridge25 : ((-26014047 : Rat) / 1099511627776) = N3.frac (-26014047) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 44 (pt 0)).hi = ((-26014047 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 44 (pt 0)).hi = N3.frac (-26014047) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS44.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS44.c1) - q11LiteralEndpoint0082FS44.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS44.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS44.s1) - q11LiteralEndpoint0082FS44.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (44 : Nat) + 1 = 45 := by decide +kernel
  have hBridge40 : (45 : Rat) = N3.frac (45) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (45 : Int)
  have hBridge41 : (((44 : Nat) : Rat) + 1) = (45 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((44 : Nat) : Rat) + 1) = N3.frac (45) 1 := hBridge41.trans hBridge40
  have hInteger43 : (45 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS44.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-812939 : Int) * 34359738368 = (-812939 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo) = N3.frac (-812939) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 73 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((176104678037 : Int) * 34359738368 + (-812939 : Int) * 274877906944) * ((1 * 2 ^ 73 : Nat) : Int) = (6050687203761402675200 : Int) * 274877906944 * 34359738368 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS44.v.lo + (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo)) = N3.frac (6050687203761402675200) ((1 * 2 ^ 73 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 73) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 73 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704392698100 : Int) * ((1 * 2 ^ 73 : Nat) : Int) ≤ (6050687203761402675200 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (6050687203761402675200 : Int) * 1099511627776 < ((704392698100 : Int) + 1) * ((1 * 2 ^ 73 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9444732965739290427391 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS44.v.lo + (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo))) = N3.frac (704392698100) 1099511627776 := FourierCross.rdnCert (704392698100 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-26014047 : Int) * 1099511627776 = (-26014047 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi) = N3.frac (-26014047) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((176104678049 : Int) * 1099511627776 + (-26014047 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (193621990533833903046656 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS44.v.hi + (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi)) = N3.frac (193621990533833903046656) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger51 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704392698149 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193621990533833903046656 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger67 : (193621990533833903046656 : Int) * 1099511627776 ≤ (704392698149 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS44.v.hi + (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi))) = N3.frac (704392698149) 1099511627776 := FourierCross.rupCert (704392698149 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-812939 : Int) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge72 : (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 34359738368 + (0 : Int) * 1) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS44.d.lo + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo)) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (34359738368 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 34359738368 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 34359738368 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS44.d.lo + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-26014047 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS44.d.hi + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS44.d.hi + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS44.c1 = q11LiteralEndpoint0082FS45.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS44.c1) - q11LiteralEndpoint0082FS44.c0) = q11LiteralEndpoint0082FS45.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS44.s1 = q11LiteralEndpoint0082FS45.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS44.s1) - q11LiteralEndpoint0082FS44.s0) = q11LiteralEndpoint0082FS45.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704392698100 : Int) * 274877906944 = (176098174525 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS44.v.lo + (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).lo))) = q11LiteralEndpoint0082FS45.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger51 hInteger93
  have hInteger95 : (704392698149 : Int) * 1099511627776 = (704392698149 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS44.v.hi + (q11LiteralEndpoint0082FS44.c1 * (q11BTab.getD 44 (pt 0)).hi))) = q11LiteralEndpoint0082FS45.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger59 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS44.d.lo + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).lo))) = q11LiteralEndpoint0082FS45.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS44.d.hi + (((((44 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS44.s1) * (q11BTab.getD 44 (pt 0)).hi))) = q11LiteralEndpoint0082FS45.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS46 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704363018811 : Rat) / 1099511627776), ((704363018861 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS46_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 46 = q11LiteralEndpoint0082FS46 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 45 q11LiteralEndpoint0082FS45 q11LiteralEndpoint0082FS46
    q11LiteralEndpoint0082FS45_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS46.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS46.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS46.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS46.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS46.v.lo = N3.frac (704363018811) 1099511627776 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS46.v.hi = N3.frac (704363018861) 1099511627776 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS46.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS46.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS45.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS45.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS45.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS45.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS45.v.lo = N3.frac (176098174525) 274877906944 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS45.v.hi = N3.frac (704392698149) 1099511627776 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS45.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS45.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS45, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-29679289 : Rat) / 1099511627776) = N3.frac (-29679289) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 45 (pt 0)).lo = ((-29679289 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 45 (pt 0)).lo = N3.frac (-29679289) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-3709911 : Rat) / 137438953472) = N3.frac (-3709911) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 45 (pt 0)).hi = ((-3709911 : Rat) / 137438953472) := by rfl
  have hBridge27 : (q11BTab.getD 45 (pt 0)).hi = N3.frac (-3709911) 137438953472 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS45.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS45.c1) - q11LiteralEndpoint0082FS45.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS45.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS45.s1) - q11LiteralEndpoint0082FS45.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (45 : Nat) + 1 = 46 := by decide +kernel
  have hBridge40 : (46 : Rat) = N3.frac (46) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (46 : Int)
  have hBridge41 : (((45 : Nat) : Rat) + 1) = (46 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((45 : Nat) : Rat) + 1) = N3.frac (46) 1 := hBridge41.trans hBridge40
  have hInteger43 : (46 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS45.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-29679289 : Int) * 1099511627776 = (-29679289 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo) = N3.frac (-29679289) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((176098174525 : Int) * 1099511627776 + (-29679289 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (193613832339524979523584 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS45.v.lo + (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo)) = N3.frac (193613832339524979523584) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704363018811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193613832339524979523584 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (193613832339524979523584 : Int) * 1099511627776 < ((704363018811 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS45.v.lo + (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo))) = N3.frac (704363018811) 1099511627776 := FourierCross.rdnCert (704363018811 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-3709911 : Int) * 137438953472 = (-3709911 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi) = N3.frac (-3709911) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((704392698149 : Int) * 137438953472 + (-3709911 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (96806916176634437435392 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS45.v.hi + (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi)) = N3.frac (96806916176634437435392) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger48 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704363018861 : Int) - 1) * ((1 * 2 ^ 77 : Nat) : Int) < (96806916176634437435392 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hInteger67 : (96806916176634437435392 : Int) * 1099511627776 ≤ (704363018861 : Int) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS45.v.hi + (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi))) = N3.frac (704363018861) 1099511627776 := FourierCross.rupCert (704363018861 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-29679289 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS45.d.lo + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS45.d.lo + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-3709911 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge80 : (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS45.d.hi + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 137438953472 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 137438953472 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS45.d.hi + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS45.c1 = q11LiteralEndpoint0082FS46.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS45.c1) - q11LiteralEndpoint0082FS45.c0) = q11LiteralEndpoint0082FS46.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS45.s1 = q11LiteralEndpoint0082FS46.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS45.s1) - q11LiteralEndpoint0082FS45.s0) = q11LiteralEndpoint0082FS46.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704363018811 : Int) * 1099511627776 = (704363018811 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS45.v.lo + (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).lo))) = q11LiteralEndpoint0082FS46.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger93
  have hInteger95 : (704363018861 : Int) * 1099511627776 = (704363018861 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS45.v.hi + (q11LiteralEndpoint0082FS45.c1 * (q11BTab.getD 45 (pt 0)).hi))) = q11LiteralEndpoint0082FS46.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS45.d.lo + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).lo))) = q11LiteralEndpoint0082FS46.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS45.d.hi + (((((45 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS45.s1) * (q11BTab.getD 45 (pt 0)).hi))) = q11LiteralEndpoint0082FS46.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS47 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((88043575955 : Rat) / 137438953472), ((704348607691 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS47_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 47 = q11LiteralEndpoint0082FS47 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 46 q11LiteralEndpoint0082FS46 q11LiteralEndpoint0082FS47
    q11LiteralEndpoint0082FS46_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS47.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS47.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS47.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS47.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS47.v.lo = N3.frac (88043575955) 137438953472 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS47.v.hi = N3.frac (704348607691) 1099511627776 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS47.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS47.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS47, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS46.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS46.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS46.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS46.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS46.v.lo = N3.frac (704363018811) 1099511627776 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS46.v.hi = N3.frac (704363018861) 1099511627776 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS46.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS46.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS46, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-14411171 : Rat) / 1099511627776) = N3.frac (-14411171) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 46 (pt 0)).lo = ((-14411171 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 46 (pt 0)).lo = N3.frac (-14411171) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-7205585 : Rat) / 549755813888) = N3.frac (-7205585) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 46 (pt 0)).hi = ((-7205585 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 46 (pt 0)).hi = N3.frac (-7205585) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS46.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS46.c1) - q11LiteralEndpoint0082FS46.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS46.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS46.s1) - q11LiteralEndpoint0082FS46.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (46 : Nat) + 1 = 47 := by decide +kernel
  have hBridge40 : (47 : Rat) = N3.frac (47) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (47 : Int)
  have hBridge41 : (((46 : Nat) : Rat) + 1) = (47 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((46 : Nat) : Rat) + 1) = N3.frac (47) 1 := hBridge41.trans hBridge40
  have hInteger43 : (47 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS46.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-14411171 : Int) * 1099511627776 = (-14411171 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo) = N3.frac (-14411171) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704363018811 : Int) * 1099511627776 + (-14411171 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774439484108015549808640 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS46.v.lo + (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo)) = N3.frac (774439484108015549808640) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704348607640 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774439484108015549808640 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774439484108015549808640 : Int) * 1099511627776 < ((704348607640 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS46.v.lo + (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo))) = N3.frac (704348607640) 1099511627776 := FourierCross.rdnCert (704348607640 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-7205585 : Int) * 549755813888 = (-7205585 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi) = N3.frac (-7205585) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704363018861 : Int) * 549755813888 + (-7205585 : Int) * 1099511627776) * ((1 * 2 ^ 79 : Nat) : Int) = (387219742082045321412608 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS46.v.hi + (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi)) = N3.frac (387219742082045321412608) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704348607691 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387219742082045321412608 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger66 : (387219742082045321412608 : Int) * 1099511627776 ≤ (704348607691 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS46.v.hi + (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi))) = N3.frac (704348607691) 1099511627776 := FourierCross.rupCert (704348607691 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-14411171 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS46.d.lo + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS46.d.lo + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-7205585 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS46.d.hi + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS46.d.hi + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS46.c1 = q11LiteralEndpoint0082FS47.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS46.c1) - q11LiteralEndpoint0082FS46.c0) = q11LiteralEndpoint0082FS47.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS46.s1 = q11LiteralEndpoint0082FS47.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS46.s1) - q11LiteralEndpoint0082FS46.s0) = q11LiteralEndpoint0082FS47.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704348607640 : Int) * 137438953472 = (88043575955 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS46.v.lo + (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).lo))) = q11LiteralEndpoint0082FS47.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger92 hInteger93
  have hInteger95 : (704348607691 : Int) * 1099511627776 = (704348607691 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS46.v.hi + (q11LiteralEndpoint0082FS46.c1 * (q11BTab.getD 46 (pt 0)).hi))) = q11LiteralEndpoint0082FS47.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS46.d.lo + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).lo))) = q11LiteralEndpoint0082FS47.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS46.d.hi + (((((46 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS46.s1) * (q11BTab.getD 46 (pt 0)).hi))) = q11LiteralEndpoint0082FS47.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩

end Li2Lean.P0.Q11Data
end
