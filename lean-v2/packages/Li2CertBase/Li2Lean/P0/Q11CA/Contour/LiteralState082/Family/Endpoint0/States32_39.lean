/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States24_31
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
def q11LiteralEndpoint0082FS32 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704054792315 : Rat) / 1099511627776), ((352027396175 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS32_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 32 = q11LiteralEndpoint0082FS32 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 31 q11LiteralEndpoint0082FS31 q11LiteralEndpoint0082FS32
    q11LiteralEndpoint0082FS31_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS32.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS32.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS32.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS32.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS32.v.lo = N3.frac (704054792315) 1099511627776 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS32.v.hi = N3.frac (352027396175) 549755813888 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS32.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS32.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS31.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS31.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS31.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS31.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS31.v.lo = N3.frac (176013698079) 274877906944 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS31.v.hi = N3.frac (704054792349) 1099511627776 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS31.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS31.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS31, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-1 : Rat) / 1099511627776) = N3.frac (-1) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 31 (pt 0)).lo = ((-1 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 31 (pt 0)).lo = N3.frac (-1) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((1 : Rat) / 1099511627776) = N3.frac (1) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 31 (pt 0)).hi = ((1 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 31 (pt 0)).hi = N3.frac (1) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS31.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS31.c1) - q11LiteralEndpoint0082FS31.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS31.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS31.s1) - q11LiteralEndpoint0082FS31.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (31 : Nat) + 1 = 32 := by decide +kernel
  have hBridge40 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (32 : Int)
  have hBridge41 : (((31 : Nat) : Rat) + 1) = (32 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((31 : Nat) : Rat) + 1) = N3.frac (32) 1 := hBridge41.trans hBridge40
  have hInteger43 : (32 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS31.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-1 : Int) * 1099511627776 = (-1 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo) = N3.frac (-1) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((176013698079 : Int) * 1099511627776 + (-1 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (193529107685439816335360 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS31.v.lo + (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo)) = N3.frac (193529107685439816335360) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704054792315 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193529107685439816335360 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (193529107685439816335360 : Int) * 1099511627776 < ((704054792315 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS31.v.lo + (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo))) = N3.frac (704054792315) 1099511627776 := FourierCross.rdnCert (704054792315 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (1 : Int) * 1099511627776 = (1 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi) = N3.frac (1) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704054792349 : Int) * 1099511627776 + (1 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774116430780242172313600 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS31.v.hi + (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi)) = N3.frac (774116430780242172313600) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger48 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704054792350 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774116430780242172313600 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774116430780242172313600 : Int) * 1099511627776 ≤ (704054792350 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS31.v.hi + (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi))) = N3.frac (704054792350) 1099511627776 := FourierCross.rupCert (704054792350 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-1 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS31.d.lo + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS31.d.lo + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (1 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger78)
  have hBridge80 : (q11LiteralEndpoint0082FS31.d.hi + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger81 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge82 : (rup (q11LiteralEndpoint0082FS31.d.hi + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger74 hBridge80 hInteger81 hInteger75
  have hInteger83 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge84 : q11LiteralEndpoint0082FS31.c1 = q11LiteralEndpoint0082FS32.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger83
  have hBridge85 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS31.c1) - q11LiteralEndpoint0082FS31.c0) = q11LiteralEndpoint0082FS32.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger83
  have hInteger86 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS31.s1 = q11LiteralEndpoint0082FS32.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS31.s1) - q11LiteralEndpoint0082FS31.s0) = q11LiteralEndpoint0082FS32.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (704054792315 : Int) * 1099511627776 = (704054792315 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn (q11LiteralEndpoint0082FS31.v.lo + (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).lo))) = q11LiteralEndpoint0082FS32.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger89
  have hInteger91 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger92 : (704054792350 : Int) * 549755813888 = (352027396175 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS31.v.hi + (q11LiteralEndpoint0082FS31.c1 * (q11BTab.getD 31 (pt 0)).hi))) = q11LiteralEndpoint0082FS32.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger91 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS31.d.lo + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).lo))) = q11LiteralEndpoint0082FS32.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS31.d.hi + (((((31 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS31.s1) * (q11BTab.getD 31 (pt 0)).hi))) = q11LiteralEndpoint0082FS32.d.hi := by simpa only [hBridge82, hBridge8] using N3.eq hInteger48 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge84, hBridge85, hBridge87, hBridge88, hBridge90, hBridge93, hBridge95, hBridge96⟩
def q11LiteralEndpoint0082FS33 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704208736895 : Rat) / 1099511627776), ((704208736931 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS33_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 33 = q11LiteralEndpoint0082FS33 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 32 q11LiteralEndpoint0082FS32 q11LiteralEndpoint0082FS33
    q11LiteralEndpoint0082FS32_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS33.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS33.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS33.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS33.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS33.v.lo = N3.frac (704208736895) 1099511627776 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS33.v.hi = N3.frac (704208736931) 1099511627776 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS33.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS33.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS32.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS32.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS32.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS32.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS32.v.lo = N3.frac (704054792315) 1099511627776 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS32.v.hi = N3.frac (352027396175) 549755813888 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS32.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS32.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS32, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((38486145 : Rat) / 274877906944) = N3.frac (38486145) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 32 (pt 0)).lo = ((38486145 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 32 (pt 0)).lo = N3.frac (38486145) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((153944581 : Rat) / 1099511627776) = N3.frac (153944581) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 32 (pt 0)).hi = ((153944581 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 32 (pt 0)).hi = N3.frac (153944581) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS32.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS32.c1) - q11LiteralEndpoint0082FS32.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS32.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS32.s1) - q11LiteralEndpoint0082FS32.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (32 : Nat) + 1 = 33 := by decide +kernel
  have hBridge40 : (33 : Rat) = N3.frac (33) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (33 : Int)
  have hBridge41 : (((32 : Nat) : Rat) + 1) = (33 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((32 : Nat) : Rat) + 1) = N3.frac (33) 1 := hBridge41.trans hBridge40
  have hInteger43 : (33 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS32.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (38486145 : Int) * 274877906944 = (38486145 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo) = N3.frac (38486145) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((704054792315 : Int) * 274877906944 + (38486145 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (193571423649375589498880 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS32.v.lo + (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo)) = N3.frac (193571423649375589498880) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704208736895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193571423649375589498880 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (193571423649375589498880 : Int) * 1099511627776 < ((704208736895 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS32.v.lo + (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo))) = N3.frac (704208736895) 1099511627776 := FourierCross.rdnCert (704208736895 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (153944581 : Int) * 1099511627776 = (153944581 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi) = N3.frac (153944581) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger62 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((352027396175 : Int) * 1099511627776 + (153944581 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (387142847318542388297728 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS32.v.hi + (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi)) = N3.frac (387142847318542388297728) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger61 hInteger51 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704208736931 : Int) - 1) * ((1 * 2 ^ 79 : Nat) : Int) < (387142847318542388297728 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hInteger67 : (387142847318542388297728 : Int) * 1099511627776 ≤ (704208736931 : Int) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS32.v.hi + (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi))) = N3.frac (704208736931) 1099511627776 := FourierCross.rupCert (704208736931 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (38486145 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge72 : (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS32.d.lo + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS32.d.lo + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (153944581 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS32.d.hi + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS32.d.hi + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS32.c1 = q11LiteralEndpoint0082FS33.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS32.c1) - q11LiteralEndpoint0082FS32.c0) = q11LiteralEndpoint0082FS33.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS32.s1 = q11LiteralEndpoint0082FS33.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS32.s1) - q11LiteralEndpoint0082FS32.s0) = q11LiteralEndpoint0082FS33.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704208736895 : Int) * 1099511627776 = (704208736895 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS32.v.lo + (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).lo))) = q11LiteralEndpoint0082FS33.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger93
  have hInteger95 : (704208736931 : Int) * 1099511627776 = (704208736931 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS32.v.hi + (q11LiteralEndpoint0082FS32.c1 * (q11BTab.getD 32 (pt 0)).hi))) = q11LiteralEndpoint0082FS33.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger51 hInteger51 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS32.d.lo + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).lo))) = q11LiteralEndpoint0082FS33.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS32.d.hi + (((((32 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS32.s1) * (q11BTab.getD 32 (pt 0)).hi))) = q11LiteralEndpoint0082FS33.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS34 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704410926359 : Rat) / 1099511627776), ((176102731599 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS34_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 34 = q11LiteralEndpoint0082FS34 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 33 q11LiteralEndpoint0082FS33 q11LiteralEndpoint0082FS34
    q11LiteralEndpoint0082FS33_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS34.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS34.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS34.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS34.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS34.v.lo = N3.frac (704410926359) 1099511627776 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS34.v.hi = N3.frac (176102731599) 274877906944 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS34.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS34.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS33.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS33.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS33.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS33.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS33.v.lo = N3.frac (704208736895) 1099511627776 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS33.v.hi = N3.frac (704208736931) 1099511627776 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS33.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS33.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS33, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((25273683 : Rat) / 137438953472) = N3.frac (25273683) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 33 (pt 0)).lo = ((25273683 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 33 (pt 0)).lo = N3.frac (25273683) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((202189465 : Rat) / 1099511627776) = N3.frac (202189465) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 33 (pt 0)).hi = ((202189465 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 33 (pt 0)).hi = N3.frac (202189465) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS33.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS33.c1) - q11LiteralEndpoint0082FS33.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS33.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS33.s1) - q11LiteralEndpoint0082FS33.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (33 : Nat) + 1 = 34 := by decide +kernel
  have hBridge40 : (34 : Rat) = N3.frac (34) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (34 : Int)
  have hBridge41 : (((33 : Nat) : Rat) + 1) = (34 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((33 : Nat) : Rat) + 1) = N3.frac (34) 1 := hBridge41.trans hBridge40
  have hInteger43 : (34 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS33.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (25273683 : Int) * 137438953472 = (25273683 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo) = N3.frac (25273683) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((704208736895 : Int) * 137438953472 + (25273683 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (96813500533023019368448 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS33.v.lo + (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo)) = N3.frac (96813500533023019368448) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704410926359 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96813500533023019368448 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96813500533023019368448 : Int) * 1099511627776 < ((704410926359 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS33.v.lo + (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo))) = N3.frac (704410926359) 1099511627776 := FourierCross.rdnCert (704410926359 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (202189465 : Int) * 1099511627776 = (202189465 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi) = N3.frac (202189465) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704208736931 : Int) * 1099511627776 + (202189465 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774508004304866085175296 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS33.v.hi + (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi)) = N3.frac (774508004304866085175296) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704410926396 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774508004304866085175296 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774508004304866085175296 : Int) * 1099511627776 ≤ (704410926396 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS33.v.hi + (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi))) = N3.frac (704410926396) 1099511627776 := FourierCross.rupCert (704410926396 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (25273683 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge71 : (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS33.d.lo + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS33.d.lo + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (202189465 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS33.d.hi + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS33.d.hi + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS33.c1 = q11LiteralEndpoint0082FS34.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS33.c1) - q11LiteralEndpoint0082FS33.c0) = q11LiteralEndpoint0082FS34.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS33.s1 = q11LiteralEndpoint0082FS34.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS33.s1) - q11LiteralEndpoint0082FS33.s0) = q11LiteralEndpoint0082FS34.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (704410926359 : Int) * 1099511627776 = (704410926359 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS33.v.lo + (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).lo))) = q11LiteralEndpoint0082FS34.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (704410926396 : Int) * 274877906944 = (176102731599 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS33.v.hi + (q11LiteralEndpoint0082FS33.c1 * (q11BTab.getD 33 (pt 0)).hi))) = q11LiteralEndpoint0082FS34.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger94 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS33.d.lo + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).lo))) = q11LiteralEndpoint0082FS34.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS33.d.hi + (((((33 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS33.s1) * (q11BTab.getD 33 (pt 0)).hi))) = q11LiteralEndpoint0082FS34.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS35 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704548715491 : Rat) / 1099511627776), ((704548715529 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS35_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 35 = q11LiteralEndpoint0082FS35 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 34 q11LiteralEndpoint0082FS34 q11LiteralEndpoint0082FS35
    q11LiteralEndpoint0082FS34_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS35.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS35.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS35.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS35.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS35.v.lo = N3.frac (704548715491) 1099511627776 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS35.v.hi = N3.frac (704548715529) 1099511627776 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS35.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS35.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS34.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS34.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS34.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS34.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS34.v.lo = N3.frac (704410926359) 1099511627776 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS34.v.hi = N3.frac (176102731599) 274877906944 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS34.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS34.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS34, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((34447283 : Rat) / 274877906944) = N3.frac (34447283) 274877906944 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 34 (pt 0)).lo = ((34447283 : Rat) / 274877906944) := by rfl
  have hBridge24 : (q11BTab.getD 34 (pt 0)).lo = N3.frac (34447283) 274877906944 := hBridge23.trans hBridge22
  have hBridge25 : ((137789133 : Rat) / 1099511627776) = N3.frac (137789133) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 34 (pt 0)).hi = ((137789133 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 34 (pt 0)).hi = N3.frac (137789133) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS34.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS34.c1) - q11LiteralEndpoint0082FS34.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS34.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS34.s1) - q11LiteralEndpoint0082FS34.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (34 : Nat) + 1 = 35 := by decide +kernel
  have hBridge40 : (35 : Rat) = N3.frac (35) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (35 : Int)
  have hBridge41 : (((34 : Nat) : Rat) + 1) = (35 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((34 : Nat) : Rat) + 1) = N3.frac (35) 1 := hBridge41.trans hBridge40
  have hInteger43 : (35 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS34.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (34447283 : Int) * 274877906944 = (34447283 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo) = N3.frac (34447283) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((704410926359 : Int) * 274877906944 + (34447283 : Int) * 1099511627776) * ((1 * 2 ^ 78 : Nat) : Int) = (193664876254249829269504 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS34.v.lo + (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo)) = N3.frac (193664876254249829269504) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704548715491 : Int) * ((1 * 2 ^ 78 : Nat) : Int) ≤ (193664876254249829269504 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (193664876254249829269504 : Int) * 1099511627776 < ((704548715491 : Int) + 1) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS34.v.lo + (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo))) = N3.frac (704548715491) 1099511627776 := FourierCross.rdnCert (704548715491 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (137789133 : Int) * 1099511627776 = (137789133 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi) = N3.frac (137789133) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : ((176102731599 : Int) * 1099511627776 + (137789133 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (193664876264695189733376 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge62 : (q11LiteralEndpoint0082FS34.v.hi + (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi)) = N3.frac (193664876264695189733376) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger48 hInteger51 hInteger52 hInteger61)
  have hInteger63 : ((704548715529 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193664876264695189733376 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger64 : (193664876264695189733376 : Int) * 1099511627776 ≤ (704548715529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge65 : (rup (q11LiteralEndpoint0082FS34.v.hi + (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi))) = N3.frac (704548715529) 1099511627776 := FourierCross.rupCert (704548715529 : Int) hInteger55 hBridge62 hInteger63 hInteger64
  have hInteger66 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge67 : (0 : Rat) ≤ ((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger66
  have hInteger68 : (0 : Int) * (34447283 : Int) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge69 : (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger68)
  have hInteger70 : ((0 : Int) * 274877906944 + (0 : Int) * 1) * 274877906944 = (0 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge71 : (q11LiteralEndpoint0082FS34.d.lo + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo)) = N3.frac (0) 274877906944 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge69).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : 0 < (274877906944 : Nat) := by decide +kernel
  have hInteger73 : (0 : Int) * 274877906944 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger74 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 274877906944 := by decide +kernel
  have hBridge75 : (rdn (q11LiteralEndpoint0082FS34.d.lo + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger72 hBridge71 hInteger73 hInteger74
  have hInteger76 : (0 : Int) * (137789133 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge77 : (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger76)
  have hInteger78 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (q11LiteralEndpoint0082FS34.d.hi + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge77).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger81 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger82 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge83 : (rup (q11LiteralEndpoint0082FS34.d.hi + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger80 hBridge79 hInteger81 hInteger82
  have hInteger84 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge85 : q11LiteralEndpoint0082FS34.c1 = q11LiteralEndpoint0082FS35.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger84
  have hBridge86 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS34.c1) - q11LiteralEndpoint0082FS34.c0) = q11LiteralEndpoint0082FS35.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger84
  have hInteger87 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS34.s1 = q11LiteralEndpoint0082FS35.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS34.s1) - q11LiteralEndpoint0082FS34.s0) = q11LiteralEndpoint0082FS35.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (704548715491 : Int) * 1099511627776 = (704548715491 : Int) * 1099511627776 := by decide +kernel
  have hBridge91 : (rdn (q11LiteralEndpoint0082FS34.v.lo + (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).lo))) = q11LiteralEndpoint0082FS35.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger90
  have hInteger92 : (704548715529 : Int) * 1099511627776 = (704548715529 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rup (q11LiteralEndpoint0082FS34.v.hi + (q11LiteralEndpoint0082FS34.c1 * (q11BTab.getD 34 (pt 0)).hi))) = q11LiteralEndpoint0082FS35.v.hi := by simpa only [hBridge65, hBridge6] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rdn (q11LiteralEndpoint0082FS34.d.lo + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).lo))) = q11LiteralEndpoint0082FS35.d.lo := by simpa only [hBridge75, hBridge7] using N3.eq hInteger51 hInteger28 hInteger94
  have hBridge96 : (rup (q11LiteralEndpoint0082FS34.d.hi + (((((34 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS34.s1) * (q11BTab.getD 34 (pt 0)).hi))) = q11LiteralEndpoint0082FS35.d.hi := by simpa only [hBridge83, hBridge8] using N3.eq hInteger51 hInteger28 hInteger94
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge67]
  exact ⟨hBridge85, hBridge86, hBridge88, hBridge89, hBridge91, hBridge93, hBridge95, hBridge96⟩
def q11LiteralEndpoint0082FS36 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704563421371 : Rat) / 1099511627776), ((352281710705 : Rat) / 549755813888)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS36_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 36 = q11LiteralEndpoint0082FS36 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 35 q11LiteralEndpoint0082FS35 q11LiteralEndpoint0082FS36
    q11LiteralEndpoint0082FS35_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS36.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS36.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS36.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS36.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS36.v.lo = N3.frac (704563421371) 1099511627776 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS36.v.hi = N3.frac (352281710705) 549755813888 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS36.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS36.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS35.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS35.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS35.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS35.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS35.v.lo = N3.frac (704548715491) 1099511627776 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS35.v.hi = N3.frac (704548715529) 1099511627776 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS35.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS35.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS35, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((1838235 : Rat) / 137438953472) = N3.frac (1838235) 137438953472 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 35 (pt 0)).lo = ((1838235 : Rat) / 137438953472) := by rfl
  have hBridge24 : (q11BTab.getD 35 (pt 0)).lo = N3.frac (1838235) 137438953472 := hBridge23.trans hBridge22
  have hBridge25 : ((14705881 : Rat) / 1099511627776) = N3.frac (14705881) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 35 (pt 0)).hi = ((14705881 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 35 (pt 0)).hi = N3.frac (14705881) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS35.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS35.c1) - q11LiteralEndpoint0082FS35.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS35.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS35.s1) - q11LiteralEndpoint0082FS35.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (35 : Nat) + 1 = 36 := by decide +kernel
  have hBridge40 : (36 : Rat) = N3.frac (36) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (36 : Int)
  have hBridge41 : (((35 : Nat) : Rat) + 1) = (36 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((35 : Nat) : Rat) + 1) = N3.frac (36) 1 := hBridge41.trans hBridge40
  have hInteger43 : (36 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS35.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (1838235 : Int) * 137438953472 = (1838235 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo) = N3.frac (1838235) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((704548715491 : Int) * 137438953472 + (1838235 : Int) * 1099511627776) * ((1 * 2 ^ 77 : Nat) : Int) = (96834459287881999450112 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS35.v.lo + (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo)) = N3.frac (96834459287881999450112) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704563421371 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96834459287881999450112 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96834459287881999450112 : Int) * 1099511627776 < ((704563421371 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS35.v.lo + (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo))) = N3.frac (704563421371) 1099511627776 := FourierCross.rdnCert (704563421371 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1 : Int) * (14705881 : Int) * 1099511627776 = (14705881 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi) = N3.frac (14705881) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger59)
  have hInteger61 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((704548715529 : Int) * 1099511627776 + (14705881 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774675674345936949084160 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS35.v.hi + (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi)) = N3.frac (774675674345936949084160) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger51 hInteger51 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704563421410 : Int) - 1) * ((1 * 2 ^ 80 : Nat) : Int) < (774675674345936949084160 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hInteger66 : (774675674345936949084160 : Int) * 1099511627776 ≤ (704563421410 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS35.v.hi + (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi))) = N3.frac (704563421410) 1099511627776 := FourierCross.rupCert (704563421410 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (1838235 : Int) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge71 : (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 137438953472 + (0 : Int) * 1) * 137438953472 = (0 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS35.d.lo + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo)) = N3.frac (0) 137438953472 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (137438953472 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 137438953472 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 137438953472 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS35.d.lo + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (14705881 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge79 : (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger51 hInteger51 hInteger78)
  have hInteger80 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS35.d.hi + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger51 hInteger51 hInteger80)
  have hInteger82 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS35.d.hi + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS35.c1 = q11LiteralEndpoint0082FS36.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS35.c1) - q11LiteralEndpoint0082FS35.c0) = q11LiteralEndpoint0082FS36.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS35.s1 = q11LiteralEndpoint0082FS36.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS35.s1) - q11LiteralEndpoint0082FS35.s0) = q11LiteralEndpoint0082FS36.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (704563421371 : Int) * 1099511627776 = (704563421371 : Int) * 1099511627776 := by decide +kernel
  have hBridge93 : (rdn (q11LiteralEndpoint0082FS35.v.lo + (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).lo))) = q11LiteralEndpoint0082FS36.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger51 hInteger51 hInteger92
  have hInteger94 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger95 : (704563421410 : Int) * 549755813888 = (352281710705 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS35.v.hi + (q11LiteralEndpoint0082FS35.c1 * (q11BTab.getD 35 (pt 0)).hi))) = q11LiteralEndpoint0082FS36.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger51 hInteger94 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS35.d.lo + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).lo))) = q11LiteralEndpoint0082FS36.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger51 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS35.d.hi + (((((35 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS35.s1) * (q11BTab.getD 35 (pt 0)).hi))) = q11LiteralEndpoint0082FS36.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger51 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge93, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS37 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((176118015353 : Rat) / 274877906944), ((176118015363 : Rat) / 274877906944)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS37_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 37 = q11LiteralEndpoint0082FS37 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 36 q11LiteralEndpoint0082FS36 q11LiteralEndpoint0082FS37
    q11LiteralEndpoint0082FS36_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS37.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS37.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS37.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS37.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS37.v.lo = N3.frac (176118015353) 274877906944 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS37.v.hi = N3.frac (176118015363) 274877906944 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS37.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS37.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS36.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS36.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS36.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS36.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS36.v.lo = N3.frac (704563421371) 1099511627776 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS36.v.hi = N3.frac (352281710705) 549755813888 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS36.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS36.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS36, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-91359959 : Rat) / 1099511627776) = N3.frac (-91359959) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 36 (pt 0)).lo = ((-91359959 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 36 (pt 0)).lo = N3.frac (-91359959) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-45679979 : Rat) / 549755813888) = N3.frac (-45679979) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 36 (pt 0)).hi = ((-45679979 : Rat) / 549755813888) := by rfl
  have hBridge27 : (q11BTab.getD 36 (pt 0)).hi = N3.frac (-45679979) 549755813888 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS36.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS36.c1) - q11LiteralEndpoint0082FS36.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS36.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS36.s1) - q11LiteralEndpoint0082FS36.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (36 : Nat) + 1 = 37 := by decide +kernel
  have hBridge40 : (37 : Rat) = N3.frac (37) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (37 : Int)
  have hBridge41 : (((36 : Nat) : Rat) + 1) = (37 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((36 : Nat) : Rat) + 1) = N3.frac (37) 1 := hBridge41.trans hBridge40
  have hInteger43 : (37 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS36.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-91359959 : Int) * 1099511627776 = (-91359959 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo) = N3.frac (-91359959) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger52 : ((704563421371 : Int) * 1099511627776 + (-91359959 : Int) * 1099511627776) * ((1 * 2 ^ 80 : Nat) : Int) = (774575222965822356979712 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge53 : (q11LiteralEndpoint0082FS36.v.lo + (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo)) = N3.frac (774575222965822356979712) ((1 * 2 ^ 80 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger48 hInteger48 hInteger51 hInteger52)
  have hInteger54 : 0 < ((1 * 2 ^ 80) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger55 : (704472061412 : Int) * ((1 * 2 ^ 80 : Nat) : Int) ≤ (774575222965822356979712 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger56 : (774575222965822356979712 : Int) * 1099511627776 < ((704472061412 : Int) + 1) * ((1 * 2 ^ 80 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208925819614629174706175 rfl
  have hBridge57 : (rdn (q11LiteralEndpoint0082FS36.v.lo + (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo))) = N3.frac (704472061412) 1099511627776 := FourierCross.rdnCert (704472061412 : Int) hInteger54 hBridge53 hInteger55 hInteger56
  have hInteger58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger59 : (1 : Int) * (-45679979 : Int) * 549755813888 = (-45679979 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge60 : (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi) = N3.frac (-45679979) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger59)
  have hInteger61 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger62 : ((352281710705 : Int) * 549755813888 + (-45679979 : Int) * 549755813888) * ((1 * 2 ^ 78 : Nat) : Int) = (193643805752450705522688 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge63 : (q11LiteralEndpoint0082FS36.v.hi + (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi)) = N3.frac (193643805752450705522688) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge60).trans (N3.add hInteger58 hInteger58 hInteger61 hInteger62)
  have hInteger64 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger65 : ((704472061452 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193643805752450705522688 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger66 : (193643805752450705522688 : Int) * 1099511627776 ≤ (704472061452 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge67 : (rup (q11LiteralEndpoint0082FS36.v.hi + (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi))) = N3.frac (704472061452) 1099511627776 := FourierCross.rupCert (704472061452 : Int) hInteger64 hBridge63 hInteger65 hInteger66
  have hInteger68 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge69 : (0 : Rat) ≤ ((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger68
  have hInteger70 : (0 : Int) * (-91359959 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge71 : (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger70)
  have hInteger72 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge73 : (q11LiteralEndpoint0082FS36.d.lo + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge71).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger72)
  have hInteger74 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger75 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge77 : (rdn (q11LiteralEndpoint0082FS36.d.lo + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger74 hBridge73 hInteger75 hInteger76
  have hInteger78 : (0 : Int) * (-45679979 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge79 : (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger58 hInteger58 hInteger78)
  have hInteger80 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge81 : (q11LiteralEndpoint0082FS36.d.hi + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge79).trans (N3.add hInteger28 hInteger58 hInteger58 hInteger80)
  have hInteger82 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger83 : ((0 : Int) - 1) * 549755813888 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger84 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 549755813888 := by decide +kernel
  have hBridge85 : (rup (q11LiteralEndpoint0082FS36.d.hi + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger82 hBridge81 hInteger83 hInteger84
  have hInteger86 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge87 : q11LiteralEndpoint0082FS36.c1 = q11LiteralEndpoint0082FS37.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger86
  have hBridge88 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS36.c1) - q11LiteralEndpoint0082FS36.c0) = q11LiteralEndpoint0082FS37.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger86
  have hInteger89 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge90 : q11LiteralEndpoint0082FS36.s1 = q11LiteralEndpoint0082FS37.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger89
  have hBridge91 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS36.s1) - q11LiteralEndpoint0082FS36.s0) = q11LiteralEndpoint0082FS37.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger89
  have hInteger92 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger93 : (704472061412 : Int) * 274877906944 = (176118015353 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS36.v.lo + (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).lo))) = q11LiteralEndpoint0082FS37.v.lo := by simpa only [hBridge57, hBridge5] using N3.eq hInteger48 hInteger92 hInteger93
  have hInteger95 : (704472061452 : Int) * 274877906944 = (176118015363 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS36.v.hi + (q11LiteralEndpoint0082FS36.c1 * (q11BTab.getD 36 (pt 0)).hi))) = q11LiteralEndpoint0082FS37.v.hi := by simpa only [hBridge67, hBridge6] using N3.eq hInteger48 hInteger92 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS36.d.lo + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).lo))) = q11LiteralEndpoint0082FS37.d.lo := by simpa only [hBridge77, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS36.d.hi + (((((36 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS36.s1) * (q11BTab.getD 36 (pt 0)).hi))) = q11LiteralEndpoint0082FS37.d.hi := by simpa only [hBridge85, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge69]
  exact ⟨hBridge87, hBridge88, hBridge90, hBridge91, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS38 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((352172206451 : Rat) / 549755813888), ((704344412943 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS38_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 38 = q11LiteralEndpoint0082FS38 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 37 q11LiteralEndpoint0082FS37 q11LiteralEndpoint0082FS38
    q11LiteralEndpoint0082FS37_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS38.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS38.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS38.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS38.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS38.v.lo = N3.frac (352172206451) 549755813888 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS38.v.hi = N3.frac (704344412943) 1099511627776 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS38.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS38.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS37.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS37.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS37.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS37.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS37.v.lo = N3.frac (176118015353) 274877906944 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS37.v.hi = N3.frac (176118015363) 274877906944 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS37.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS37.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS37, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-63824255 : Rat) / 549755813888) = N3.frac (-63824255) 549755813888 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 37 (pt 0)).lo = ((-63824255 : Rat) / 549755813888) := by rfl
  have hBridge24 : (q11BTab.getD 37 (pt 0)).lo = N3.frac (-63824255) 549755813888 := hBridge23.trans hBridge22
  have hBridge25 : ((-127648509 : Rat) / 1099511627776) = N3.frac (-127648509) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 37 (pt 0)).hi = ((-127648509 : Rat) / 1099511627776) := by rfl
  have hBridge27 : (q11BTab.getD 37 (pt 0)).hi = N3.frac (-127648509) 1099511627776 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS37.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS37.c1) - q11LiteralEndpoint0082FS37.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS37.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS37.s1) - q11LiteralEndpoint0082FS37.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (37 : Nat) + 1 = 38 := by decide +kernel
  have hBridge40 : (38 : Rat) = N3.frac (38) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (38 : Int)
  have hBridge41 : (((37 : Nat) : Rat) + 1) = (38 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((37 : Nat) : Rat) + 1) = N3.frac (38) 1 := hBridge41.trans hBridge40
  have hInteger43 : (38 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS37.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-63824255 : Int) * 549755813888 = (-63824255 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo) = N3.frac (-63824255) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 77 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((176118015353 : Int) * 549755813888 + (-63824255 : Int) * 274877906944) * ((1 * 2 ^ 77 : Nat) : Int) = (96804358993101134495744 : Int) * 274877906944 * 549755813888 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS37.v.lo + (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo)) = N3.frac (96804358993101134495744) ((1 * 2 ^ 77 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 77) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 77 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704344412902 : Int) * ((1 * 2 ^ 77 : Nat) : Int) ≤ (96804358993101134495744 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (96804358993101134495744 : Int) * 1099511627776 < ((704344412902 : Int) + 1) * ((1 * 2 ^ 77 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151115727451828646838271 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS37.v.lo + (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo))) = N3.frac (704344412902) 1099511627776 := FourierCross.rdnCert (704344412902 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-127648509 : Int) * 1099511627776 = (-127648509 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi) = N3.frac (-127648509) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((176118015363 : Int) * 1099511627776 + (-127648509 : Int) * 274877906944) * ((1 * 2 ^ 78 : Nat) : Int) = (193608717997472263176192 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS37.v.hi + (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi)) = N3.frac (193608717997472263176192) ((1 * 2 ^ 78 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger51 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 78) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704344412943 : Int) - 1) * ((1 * 2 ^ 78 : Nat) : Int) < (193608717997472263176192 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302231454903657293676543 rfl
  have hInteger67 : (193608717997472263176192 : Int) * 1099511627776 ≤ (704344412943 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS37.v.hi + (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi))) = N3.frac (704344412943) 1099511627776 := FourierCross.rupCert (704344412943 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-63824255 : Int) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge72 : (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 549755813888 + (0 : Int) * 1) * 549755813888 = (0 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS37.d.lo + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo)) = N3.frac (0) 549755813888 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (549755813888 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 549755813888 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 549755813888 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS37.d.lo + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-127648509 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge80 : (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS37.d.hi + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 1099511627776 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS37.d.hi + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS37.c1 = q11LiteralEndpoint0082FS38.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS37.c1) - q11LiteralEndpoint0082FS37.c0) = q11LiteralEndpoint0082FS38.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS37.s1 = q11LiteralEndpoint0082FS38.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS37.s1) - q11LiteralEndpoint0082FS37.s0) = q11LiteralEndpoint0082FS38.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704344412902 : Int) * 549755813888 = (352172206451 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS37.v.lo + (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).lo))) = q11LiteralEndpoint0082FS38.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger59 hInteger48 hInteger93
  have hInteger95 : (704344412943 : Int) * 1099511627776 = (704344412943 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS37.v.hi + (q11LiteralEndpoint0082FS37.c1 * (q11BTab.getD 37 (pt 0)).hi))) = q11LiteralEndpoint0082FS38.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger59 hInteger59 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS37.d.lo + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).lo))) = q11LiteralEndpoint0082FS38.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger59 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS37.d.hi + (((((37 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS37.s1) * (q11BTab.getD 37 (pt 0)).hi))) = q11LiteralEndpoint0082FS38.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger59 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩
def q11LiteralEndpoint0082FS39 : FS := ⟨((1 : Rat) / 1), ((1 : Rat) / 1), ((0 : Rat) / 1), ((0 : Rat) / 1), ⟨((704255331141 : Rat) / 1099511627776), ((704255331183 : Rat) / 1099511627776)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralEndpoint0082FS39_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 39 = q11LiteralEndpoint0082FS39 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) 38 q11LiteralEndpoint0082FS38 q11LiteralEndpoint0082FS39
    q11LiteralEndpoint0082FS38_exact ?_
  have hBridge1 : q11LiteralEndpoint0082FS39.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralEndpoint0082FS39.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralEndpoint0082FS39.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralEndpoint0082FS39.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralEndpoint0082FS39.v.lo = N3.frac (704255331141) 1099511627776 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralEndpoint0082FS39.v.hi = N3.frac (704255331183) 1099511627776 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralEndpoint0082FS39.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralEndpoint0082FS39.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS39, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (2 : Int)
  have hBridge14 : q11LiteralEndpoint0082FS38.c0 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralEndpoint0082FS38.c1 = N3.frac (1) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralEndpoint0082FS38.s0 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11LiteralEndpoint0082FS38.s1 = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11LiteralEndpoint0082FS38.v.lo = N3.frac (352172206451) 549755813888 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11LiteralEndpoint0082FS38.v.hi = N3.frac (704344412943) 1099511627776 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11LiteralEndpoint0082FS38.d.lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralEndpoint0082FS38.d.hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS38, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : ((-89081761 : Rat) / 1099511627776) = N3.frac (-89081761) 1099511627776 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11BTab.getD 38 (pt 0)).lo = ((-89081761 : Rat) / 1099511627776) := by rfl
  have hBridge24 : (q11BTab.getD 38 (pt 0)).lo = N3.frac (-89081761) 1099511627776 := hBridge23.trans hBridge22
  have hBridge25 : ((-2783805 : Rat) / 34359738368) = N3.frac (-2783805) 34359738368 := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : (q11BTab.getD 38 (pt 0)).hi = ((-2783805 : Rat) / 34359738368) := by rfl
  have hBridge27 : (q11BTab.getD 38 (pt 0)).hi = N3.frac (-2783805) 34359738368 := hBridge26.trans hBridge25
  have hInteger28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInteger29 : (2 : Int) * (1 : Int) * 1 = (2 : Int) * 1 * 1 := by decide +kernel
  have hBridge30 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hBridge31 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS38.c1) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge30 hBridge15).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger32 : ((2 : Int) * 1 - (1 : Int) * 1) * 1 = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge33 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS38.c1) - q11LiteralEndpoint0082FS38.c0) = N3.frac (1) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge31 hBridge14).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger32)
  have hBridge34 : ((2 : Rat) * (1 : Rat)) = N3.frac (2) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger29)
  have hInteger35 : (2 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge36 : (((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS38.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge34 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger35)
  have hInteger37 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge38 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS38.s1) - q11LiteralEndpoint0082FS38.s0) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a - b) hBridge36 hBridge16).trans (N3.sub hInteger28 hInteger28 hInteger28 hInteger37)
  have hInteger39 : (38 : Nat) + 1 = 39 := by decide +kernel
  have hBridge40 : (39 : Rat) = N3.frac (39) 1 := by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using N3.ofInt (39 : Int)
  have hBridge41 : (((38 : Nat) : Rat) + 1) = (39 : Rat) := by exact_mod_cast hInteger39
  have hBridge42 : (((38 : Nat) : Rat) + 1) = N3.frac (39) 1 := hBridge41.trans hBridge40
  have hInteger43 : (39 : Int) * (0 : Int) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
  have hBridge44 : ((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) = N3.frac (0) 1 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge42 hBridge17).trans (N3.mul hInteger28 hInteger28 hInteger28 hInteger43)
  have hInteger45 : 0 < (1 : Int) := by decide +kernel
  have hInteger46 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge47 : (0 : Rat) ≤ q11LiteralEndpoint0082FS38.c1 := by simpa only [hBridge11, hBridge15] using N3.le hInteger45 hInteger45 hInteger46
  have hInteger48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInteger49 : (1 : Int) * (-89081761 : Int) * 1099511627776 = (-89081761 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge50 : (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo) = N3.frac (-89081761) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger49)
  have hInteger51 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInteger52 : (((1 * 2 ^ 79 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger53 : ((352172206451 : Int) * 1099511627776 + (-89081761 : Int) * 549755813888) * ((1 * 2 ^ 79 : Nat) : Int) = (387168462756383406686208 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge54 : (q11LiteralEndpoint0082FS38.v.lo + (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo)) = N3.frac (387168462756383406686208) ((1 * 2 ^ 79 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge50).trans (N3.add hInteger51 hInteger48 hInteger52 hInteger53)
  have hInteger55 : 0 < ((1 * 2 ^ 79) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 79 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger56 : (704255331141 : Int) * ((1 * 2 ^ 79 : Nat) : Int) ≤ (387168462756383406686208 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hInteger57 : (387168462756383406686208 : Int) * 1099511627776 < ((704255331141 : Int) + 1) * ((1 * 2 ^ 79 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 604462909807314587353087 rfl
  have hBridge58 : (rdn (q11LiteralEndpoint0082FS38.v.lo + (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo))) = N3.frac (704255331141) 1099511627776 := FourierCross.rdnCert (704255331141 : Int) hInteger55 hBridge54 hInteger56 hInteger57
  have hInteger59 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInteger60 : (1 : Int) * (-2783805 : Int) * 34359738368 = (-2783805 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge61 : (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi) = N3.frac (-2783805) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger60)
  have hInteger62 : (((1 * 2 ^ 75 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger63 : ((704344412943 : Int) * 34359738368 + (-2783805 : Int) * 1099511627776) * ((1 * 2 ^ 75 : Nat) : Int) = (24198028923717071929344 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge64 : (q11LiteralEndpoint0082FS38.v.hi + (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi)) = N3.frac (24198028923717071929344) ((1 * 2 ^ 75 : Nat) : Int) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge19 hBridge61).trans (N3.add hInteger48 hInteger59 hInteger62 hInteger63)
  have hInteger65 : 0 < ((1 * 2 ^ 75) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1 75 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInteger66 : ((704255331183 : Int) - 1) * ((1 * 2 ^ 75 : Nat) : Int) < (24198028923717071929344 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37778931862957161709567 rfl
  have hInteger67 : (24198028923717071929344 : Int) * 1099511627776 ≤ (704255331183 : Int) * ((1 * 2 ^ 75 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 0 rfl
  have hBridge68 : (rup (q11LiteralEndpoint0082FS38.v.hi + (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi))) = N3.frac (704255331183) 1099511627776 := FourierCross.rupCert (704255331183 : Int) hInteger65 hBridge64 hInteger66 hInteger67
  have hInteger69 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ ((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) := by simpa only [hBridge11, hBridge44] using N3.le hInteger45 hInteger45 hInteger69
  have hInteger71 : (0 : Int) * (-89081761 : Int) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge72 : (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge24).trans (N3.mul hInteger28 hInteger48 hInteger48 hInteger71)
  have hInteger73 : ((0 : Int) * 1099511627776 + (0 : Int) * 1) * 1099511627776 = (0 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge74 : (q11LiteralEndpoint0082FS38.d.lo + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo)) = N3.frac (0) 1099511627776 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge20 hBridge72).trans (N3.add hInteger28 hInteger48 hInteger48 hInteger73)
  have hInteger75 : 0 < (1099511627776 : Nat) := by decide +kernel
  have hInteger76 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger77 : (0 : Int) * 1099511627776 < ((0 : Int) + 1) * 1099511627776 := by decide +kernel
  have hBridge78 : (rdn (q11LiteralEndpoint0082FS38.d.lo + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo))) = N3.frac (0) 1099511627776 := FourierCross.rdnCert (0 : Int) hInteger75 hBridge74 hInteger76 hInteger77
  have hInteger79 : (0 : Int) * (-2783805 : Int) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge80 : (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a * b) hBridge44 hBridge27).trans (N3.mul hInteger28 hInteger59 hInteger59 hInteger79)
  have hInteger81 : ((0 : Int) * 34359738368 + (0 : Int) * 1) * 34359738368 = (0 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge82 : (q11LiteralEndpoint0082FS38.d.hi + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi)) = N3.frac (0) 34359738368 := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge80).trans (N3.add hInteger28 hInteger59 hInteger59 hInteger81)
  have hInteger83 : 0 < (34359738368 : Nat) := by decide +kernel
  have hInteger84 : ((0 : Int) - 1) * 34359738368 < (0 : Int) * 1099511627776 := by decide +kernel
  have hInteger85 : (0 : Int) * 1099511627776 ≤ (0 : Int) * 34359738368 := by decide +kernel
  have hBridge86 : (rup (q11LiteralEndpoint0082FS38.d.hi + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi))) = N3.frac (0) 1099511627776 := FourierCross.rupCert (0 : Int) hInteger83 hBridge82 hInteger84 hInteger85
  have hInteger87 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge88 : q11LiteralEndpoint0082FS38.c1 = q11LiteralEndpoint0082FS39.c0 := by simpa only [hBridge15, hBridge1] using N3.eq hInteger28 hInteger28 hInteger87
  have hBridge89 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS38.c1) - q11LiteralEndpoint0082FS38.c0) = q11LiteralEndpoint0082FS39.c1 := by simpa only [hBridge33, hBridge2] using N3.eq hInteger28 hInteger28 hInteger87
  have hInteger90 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge91 : q11LiteralEndpoint0082FS38.s1 = q11LiteralEndpoint0082FS39.s0 := by simpa only [hBridge17, hBridge3] using N3.eq hInteger28 hInteger28 hInteger90
  have hBridge92 : ((((2 : Rat) * (1 : Rat)) * q11LiteralEndpoint0082FS38.s1) - q11LiteralEndpoint0082FS38.s0) = q11LiteralEndpoint0082FS39.s1 := by simpa only [hBridge38, hBridge4] using N3.eq hInteger28 hInteger28 hInteger90
  have hInteger93 : (704255331141 : Int) * 1099511627776 = (704255331141 : Int) * 1099511627776 := by decide +kernel
  have hBridge94 : (rdn (q11LiteralEndpoint0082FS38.v.lo + (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).lo))) = q11LiteralEndpoint0082FS39.v.lo := by simpa only [hBridge58, hBridge5] using N3.eq hInteger48 hInteger48 hInteger93
  have hInteger95 : (704255331183 : Int) * 1099511627776 = (704255331183 : Int) * 1099511627776 := by decide +kernel
  have hBridge96 : (rup (q11LiteralEndpoint0082FS38.v.hi + (q11LiteralEndpoint0082FS38.c1 * (q11BTab.getD 38 (pt 0)).hi))) = q11LiteralEndpoint0082FS39.v.hi := by simpa only [hBridge68, hBridge6] using N3.eq hInteger48 hInteger48 hInteger95
  have hInteger97 : (0 : Int) * 1 = (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge98 : (rdn (q11LiteralEndpoint0082FS38.d.lo + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).lo))) = q11LiteralEndpoint0082FS39.d.lo := by simpa only [hBridge78, hBridge7] using N3.eq hInteger48 hInteger28 hInteger97
  have hBridge99 : (rup (q11LiteralEndpoint0082FS38.d.hi + (((((38 : Nat) : Rat) + 1) * q11LiteralEndpoint0082FS38.s1) * (q11BTab.getD 38 (pt 0)).hi))) = q11LiteralEndpoint0082FS39.d.hi := by simpa only [hBridge86, hBridge8] using N3.eq hInteger48 hInteger28 hInteger97
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge47, if_pos hBridge70]
  exact ⟨hBridge88, hBridge89, hBridge91, hBridge92, hBridge94, hBridge96, hBridge98, hBridge99⟩

end Li2Lean.P0.Q11Data
end
