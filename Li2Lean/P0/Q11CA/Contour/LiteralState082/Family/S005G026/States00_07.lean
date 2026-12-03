/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.LiteralCoordinates
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor

private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

def q11LiteralS005G026082FS00 : FS := ⟨((1 : Rat) / 1), ((-1862350866541480161 : Rat) / 2362350866541480161), ((0 : Rat) / 1), ((1453392881000000000 : Rat) / 2362350866541480161), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G026082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 0 = q11LiteralS005G026082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S q11LiteralS005G026082FS00 ?_
  have hBridge1 : q11LiteralS005G026082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS00.c1 = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS00.s1 = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G026082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-1862350866541480161 : Int) * 2362350866541480161 = (-1862350866541480161 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge21 : q11LiteralS005G026082C = q11LiteralS005G026082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G026082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1453392881000000000 : Int) * 2362350866541480161 = (1453392881000000000 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge29 : q11LiteralS005G026082S = q11LiteralS005G026082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G026082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G026082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G026082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G026082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G026082FS01 : FS := ⟨((-1862350866541480161 : Rat) / 2362350866541480161), ((1355999883566321888813539616756585921 : Rat) / 5580701616649282210813539616756585921), ((1453392881000000000 : Rat) / 2362350866541480161), ((-5413454982711136714400267682000000000 : Rat) / 5580701616649282210813539616756585921), ⟨((-371188340875 : Rat) / 1099511627776), ((-371188340873 : Rat) / 1099511627776)⟩, ⟨((289678224349 : Rat) / 1099511627776), ((289678224351 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G026082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 1 = q11LiteralS005G026082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 0 q11LiteralS005G026082FS00 q11LiteralS005G026082FS01
    q11LiteralS005G026082FS00_exact ?_
  have hBridge1 : q11LiteralS005G026082FS01.c0 = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS01.c1 = N3.frac (1355999883566321888813539616756585921) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS01.s0 = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS01.s1 = N3.frac (-5413454982711136714400267682000000000) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS01.v.lo = N3.frac (-371188340875) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS01.v.hi = N3.frac (-371188340873) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS01.d.lo = N3.frac (289678224349) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS01.d.hi = N3.frac (289678224351) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS00.c1 = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS00.s1 = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G026082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (-1862350866541480161 : Int) * (5580701616649282210813539616756585921 : Int) = (6936701500215604099627079233513171842 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS00.c1) = N3.frac (6936701500215604099627079233513171842) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((6936701500215604099627079233513171842 : Int) * 1 - (1 : Int) * 5580701616649282210813539616756585921) * (5580701616649282210813539616756585921 : Int) = (1355999883566321888813539616756585921 : Int) * 5580701616649282210813539616756585921 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS00.c1) - q11LiteralS005G026082FS00.c0) = N3.frac (1355999883566321888813539616756585921) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (1453392881000000000 : Int) * (5580701616649282210813539616756585921 : Int) = (-5413454982711136714400267682000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS00.s1) = N3.frac (-5413454982711136714400267682000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5413454982711136714400267682000000000 : Int) * 1 - (0 : Int) * 5580701616649282210813539616756585921) * (5580701616649282210813539616756585921 : Int) = (-5413454982711136714400267682000000000 : Int) * 5580701616649282210813539616756585921 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS00.s1) - q11LiteralS005G026082FS00.s0) = N3.frac (-5413454982711136714400267682000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (1453392881000000000 : Int) * (2362350866541480161 : Int) = (1453392881000000000 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) = N3.frac (1453392881000000000) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-1862350866541480161 : Int) * 1 < (0 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge70 : q11LiteralS005G026082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (2597432246649066987245520551936 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-1862350866541480161 : Int) * (470844197229 : Int) * (2597432246649066987245520551936 : Int) = (-876877098715455742035474673869 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-876877098715455742035474673869) (2597432246649066987245520551936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (2597432246649066987245520551936 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2597432246649066987245520551936 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 2597432246649066987245520551936 + (-876877098715455742035474673869 : Int) * 1) * (2597432246649066987245520551936 : Int) = (-876877098715455742035474673869 : Int) * 1 * 2597432246649066987245520551936 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS00.v.lo + (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-876877098715455742035474673869) (2597432246649066987245520551936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (2597432246649066987245520551936 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-1862350866541480161 : Int) * (470844197227 : Int) * (2597432246649066987245520551936 : Int) = (-876877098711731040302391713547 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-876877098711731040302391713547) (2597432246649066987245520551936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (2597432246649066987245520551936 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2597432246649066987245520551936 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 2597432246649066987245520551936 + (-876877098711731040302391713547 : Int) * 1) * (2597432246649066987245520551936 : Int) = (-876877098711731040302391713547 : Int) * 1 * 2597432246649066987245520551936 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS00.v.hi + (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-876877098711731040302391713547) (2597432246649066987245520551936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 2362350866541480161 ≤ (1453392881000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1453392881000000000 : Int) * (470844197227 : Int) * (5073109856736458959463907328 : Int) = (1336565633417737775365234375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (1336565633417737775365234375) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 5073109856736458959463907328 + (1336565633417737775365234375 : Int) * 1) * (5073109856736458959463907328 : Int) = (1336565633417737775365234375 : Int) * 1 * 5073109856736458959463907328 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (1336565633417737775365234375) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1453392881000000000 : Int) * (470844197229 : Int) * (5073109856736458959463907328 : Int) = (1336565633423415091306640625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (1336565633423415091306640625) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 5073109856736458959463907328 + (1336565633423415091306640625 : Int) * 1) * (5073109856736458959463907328 : Int) = (1336565633423415091306640625 : Int) * 1 * 5073109856736458959463907328 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (1336565633423415091306640625) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (2597432246649066987245520551936 : Nat) := by decide +kernel
  have hInt116 : (-371188340875 : Int) * 2597432246649066987245520551936 ≤ (-876877098715455742035474673869 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-876877098715455742035474673869 : Int) * 1099511627776 < ((-371188340875 : Int) + 1) * 2597432246649066987245520551936 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS00.v.lo + (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-371188340875) 1099511627776 := root129_rdn_cert (-371188340875 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2597432246649066987245520551936 : Nat) := by decide +kernel
  have hInt120 : ((-371188340873 : Int) - 1) * 2597432246649066987245520551936 < (-876877098711731040302391713547 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-876877098711731040302391713547 : Int) * 1099511627776 ≤ (-371188340873 : Int) * 2597432246649066987245520551936 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS00.v.hi + (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-371188340873) 1099511627776 := root129_rup_cert (-371188340873 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (5073109856736458959463907328 : Nat) := by decide +kernel
  have hInt124 : (289678224349 : Int) * 5073109856736458959463907328 ≤ (1336565633417737775365234375 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1336565633417737775365234375 : Int) * 1099511627776 < ((289678224349 : Int) + 1) * 5073109856736458959463907328 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (289678224349) 1099511627776 := root129_rdn_cert (289678224349 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (5073109856736458959463907328 : Nat) := by decide +kernel
  have hInt128 : ((289678224351 : Int) - 1) * 5073109856736458959463907328 < (1336565633423415091306640625 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1336565633423415091306640625 : Int) * 1099511627776 ≤ (289678224351 : Int) * 5073109856736458959463907328 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (289678224351) 1099511627776 := root129_rup_cert (289678224351 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-1862350866541480161 : Int) * 2362350866541480161 = (-1862350866541480161 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS00.c1 = q11LiteralS005G026082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (1355999883566321888813539616756585921 : Int) * 5580701616649282210813539616756585921 = (1355999883566321888813539616756585921 : Int) * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS00.c1) - q11LiteralS005G026082FS00.c0) = q11LiteralS005G026082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1453392881000000000 : Int) * 2362350866541480161 = (1453392881000000000 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS00.s1 = q11LiteralS005G026082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-5413454982711136714400267682000000000 : Int) * 5580701616649282210813539616756585921 = (-5413454982711136714400267682000000000 : Int) * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS00.s1) - q11LiteralS005G026082FS00.s0) = q11LiteralS005G026082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-371188340875 : Int) * 1099511627776 = (-371188340875 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS00.v.lo + (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G026082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-371188340873 : Int) * 1099511627776 = (-371188340873 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS00.v.hi + (q11LiteralS005G026082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G026082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (289678224349 : Int) * 1099511627776 = (289678224349 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G026082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (289678224351 : Int) * 1099511627776 = (289678224351 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G026082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G026082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G026082FS02 : FS := ⟨((1355999883566321888813539616756585921 : Rat) / 5580701616649282210813539616756585921), ((5342529375296458406790954785188656410161007971686586719 : Rat) / 13183575300000871058869973490215980234338992028313413281), ((-5413454982711136714400267682000000000 : Rat) / 5580701616649282210813539616756585921), ((12052553155447500088068483728216470862338685203000000000 : Rat) / 13183575300000871058869973490215980234338992028313413281), ⟨((-165266018799 : Rat) / 549755813888), ((-330532037595 : Rat) / 1099511627776)⟩, ⟨((-34939897267 : Rat) / 1099511627776), ((-17469948631 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G026082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 2 = q11LiteralS005G026082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 1 q11LiteralS005G026082FS01 q11LiteralS005G026082FS02
    q11LiteralS005G026082FS01_exact ?_
  have hBridge1 : q11LiteralS005G026082FS02.c0 = N3.frac (1355999883566321888813539616756585921) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS02.c1 = N3.frac (5342529375296458406790954785188656410161007971686586719) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS02.s0 = N3.frac (-5413454982711136714400267682000000000) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS02.s1 = N3.frac (12052553155447500088068483728216470862338685203000000000) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS02.v.lo = N3.frac (-165266018799) (549755813888) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS02.v.hi = N3.frac (-330532037595) (1099511627776) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS02.d.lo = N3.frac (-34939897267) (1099511627776) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS02.d.hi = N3.frac (-17469948631) (549755813888) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS01.c0 = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS01.c1 = N3.frac (1355999883566321888813539616756585921) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS01.s0 = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS01.s1 = N3.frac (-5413454982711136714400267682000000000) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS01.v.lo = N3.frac (-371188340875) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS01.v.hi = N3.frac (-371188340873) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS01.d.lo = N3.frac (289678224349) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS01.d.hi = N3.frac (289678224351) (1099511627776) := by simp only [q11LiteralS005G026082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (1355999883566321888813539616756585921 : Int) * (13183575300000871058869973490215980234338992028313413281 : Int) = (-5050695116379771546672248896649030863677984056626826562 : Int) * 2362350866541480161 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS01.c1) = N3.frac (-5050695116379771546672248896649030863677984056626826562) (13183575300000871058869973490215980234338992028313413281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-5050695116379771546672248896649030863677984056626826562 : Int) * 2362350866541480161 - (-1862350866541480161 : Int) * 13183575300000871058869973490215980234338992028313413281) * (13183575300000871058869973490215980234338992028313413281 : Int) = (5342529375296458406790954785188656410161007971686586719 : Int) * 13183575300000871058869973490215980234338992028313413281 * 2362350866541480161 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS01.c1) - q11LiteralS005G026082FS01.c0) = N3.frac (5342529375296458406790954785188656410161007971686586719) (13183575300000871058869973490215980234338992028313413281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (-5413454982711136714400267682000000000 : Int) * (13183575300000871058869973490215980234338992028313413281 : Int) = (20163505156070757927024823425621961149784913604000000000 : Int) * 2362350866541480161 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS01.s1) = N3.frac (20163505156070757927024823425621961149784913604000000000) (13183575300000871058869973490215980234338992028313413281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((20163505156070757927024823425621961149784913604000000000 : Int) * 2362350866541480161 - (1453392881000000000 : Int) * 13183575300000871058869973490215980234338992028313413281) * (13183575300000871058869973490215980234338992028313413281 : Int) = (12052553155447500088068483728216470862338685203000000000 : Int) * 13183575300000871058869973490215980234338992028313413281 * 2362350866541480161 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS01.s1) - q11LiteralS005G026082FS01.s0) = N3.frac (12052553155447500088068483728216470862338685203000000000) (13183575300000871058869973490215980234338992028313413281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-5413454982711136714400267682000000000 : Int) * (5580701616649282210813539616756585921 : Int) = (-10826909965422273428800535364000000000 : Int) * 1 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) = N3.frac (-10826909965422273428800535364000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (5580701616649282210813539616756585921 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 5580701616649282210813539616756585921 ≤ (1355999883566321888813539616756585921 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G026082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (767005789831775878314199366655037123945889267712 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1355999883566321888813539616756585921 : Int) * (20915442193 : Int) * (767005789831775878314199366655037123945889267712 : Int) = (28361337178446136147110161209987746982713164753 : Int) * 5580701616649282210813539616756585921 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (28361337178446136147110161209987746982713164753) (767005789831775878314199366655037123945889267712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (767005789831775878314199366655037123945889267712 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6136046318654207026513594933240296991567114141696 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-371188340875 : Int) * 767005789831775878314199366655037123945889267712 + (28361337178446136147110161209987746982713164753 : Int) * 1099511627776) * (6136046318654207026513594933240296991567114141696 : Int) = (-1844600676574908251414648464650058500883668502851 : Int) * 1099511627776 * 767005789831775878314199366655037123945889267712 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS01.v.lo + (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-1844600676574908251414648464650058500883668502851) (6136046318654207026513594933240296991567114141696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (6136046318654207026513594933240296991567114141696 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1355999883566321888813539616756585921 : Int) * (167323537545 : Int) * (6136046318654207026513594933240296991567114141696 : Int) = (226890697428925089060447611568715515478461903945 : Int) * 5580701616649282210813539616756585921 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (226890697428925089060447611568715515478461903945) (6136046318654207026513594933240296991567114141696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (6136046318654207026513594933240296991567114141696 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2996116366530374524664841275996238765413629952 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-371188340873 : Int) * 6136046318654207026513594933240296991567114141696 + (226890697428925089060447611568715515478461903945 : Int) * 1099511627776) * (2996116366530374524664841275996238765413629952 : Int) = (-900683924102729906395402137861141543961620481 : Int) * 1099511627776 * 6136046318654207026513594933240296991567114141696 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS01.v.hi + (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-900683924102729906395402137861141543961620481) (2996116366530374524664841275996238765413629952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (5580701616649282210813539616756585921 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-10826909965422273428800535364000000000 : Int) * 1 < (0 : Int) * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2996116366530374524664841275996238765413629952 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-10826909965422273428800535364000000000 : Int) * (167323537545 : Int) * (2996116366530374524664841275996238765413629952 : Int) = (-884568787156088095626544073874196406923828125 : Int) * 5580701616649282210813539616756585921 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-884568787156088095626544073874196406923828125) (2996116366530374524664841275996238765413629952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (2996116366530374524664841275996238765413629952 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (6136046318654207026513594933240296991567114141696 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((289678224349 : Int) * 2996116366530374524664841275996238765413629952 + (-884568787156088095626544073874196406923828125 : Int) * 1099511627776) * (6136046318654207026513594933240296991567114141696 : Int) = (-194989141163110653929303020384740465233267209571 : Int) * 1099511627776 * 2996116366530374524664841275996238765413629952 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-194989141163110653929303020384740465233267209571) (6136046318654207026513594933240296991567114141696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (374514545816296815583105159499529845676703744 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-10826909965422273428800535364000000000 : Int) * (20915442193 : Int) * (374514545816296815583105159499529845676703744 : Int) = (-110571098393850189811873778678317486939453125 : Int) * 5580701616649282210813539616756585921 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-110571098393850189811873778678317486939453125) (374514545816296815583105159499529845676703744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (374514545816296815583105159499529845676703744 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (6136046318654207026513594933240296991567114141696 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((289678224351 : Int) * 374514545816296815583105159499529845676703744 + (-110571098393850189811873778678317486939453125 : Int) * 1099511627776) * (6136046318654207026513594933240296991567114141696 : Int) = (-194989141141122340730582182534312850635754037729 : Int) * 1099511627776 * 374514545816296815583105159499529845676703744 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-194989141141122340730582182534312850635754037729) (6136046318654207026513594933240296991567114141696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (6136046318654207026513594933240296991567114141696 : Nat) := by decide +kernel
  have hInt116 : (-330532037598 : Int) * 6136046318654207026513594933240296991567114141696 ≤ (-1844600676574908251414648464650058500883668502851 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1844600676574908251414648464650058500883668502851 : Int) * 1099511627776 < ((-330532037598 : Int) + 1) * 6136046318654207026513594933240296991567114141696 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS01.v.lo + (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-330532037598) 1099511627776 := root129_rdn_cert (-330532037598 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2996116366530374524664841275996238765413629952 : Nat) := by decide +kernel
  have hInt120 : ((-330532037595 : Int) - 1) * 2996116366530374524664841275996238765413629952 < (-900683924102729906395402137861141543961620481 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-900683924102729906395402137861141543961620481 : Int) * 1099511627776 ≤ (-330532037595 : Int) * 2996116366530374524664841275996238765413629952 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS01.v.hi + (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-330532037595) 1099511627776 := root129_rup_cert (-330532037595 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (6136046318654207026513594933240296991567114141696 : Nat) := by decide +kernel
  have hInt124 : (-34939897267 : Int) * 6136046318654207026513594933240296991567114141696 ≤ (-194989141163110653929303020384740465233267209571 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-194989141163110653929303020384740465233267209571 : Int) * 1099511627776 < ((-34939897267 : Int) + 1) * 6136046318654207026513594933240296991567114141696 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-34939897267) 1099511627776 := root129_rdn_cert (-34939897267 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (6136046318654207026513594933240296991567114141696 : Nat) := by decide +kernel
  have hInt128 : ((-34939897262 : Int) - 1) * 6136046318654207026513594933240296991567114141696 < (-194989141141122340730582182534312850635754037729 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-194989141141122340730582182534312850635754037729 : Int) * 1099511627776 ≤ (-34939897262 : Int) * 6136046318654207026513594933240296991567114141696 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-34939897262) 1099511627776 := root129_rup_cert (-34939897262 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (1355999883566321888813539616756585921 : Int) * 5580701616649282210813539616756585921 = (1355999883566321888813539616756585921 : Int) * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS01.c1 = q11LiteralS005G026082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (5342529375296458406790954785188656410161007971686586719 : Int) * 13183575300000871058869973490215980234338992028313413281 = (5342529375296458406790954785188656410161007971686586719 : Int) * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS01.c1) - q11LiteralS005G026082FS01.c0) = q11LiteralS005G026082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-5413454982711136714400267682000000000 : Int) * 5580701616649282210813539616756585921 = (-5413454982711136714400267682000000000 : Int) * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS01.s1 = q11LiteralS005G026082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (12052553155447500088068483728216470862338685203000000000 : Int) * 13183575300000871058869973490215980234338992028313413281 = (12052553155447500088068483728216470862338685203000000000 : Int) * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS01.s1) - q11LiteralS005G026082FS01.s0) = q11LiteralS005G026082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-330532037598 : Int) * 549755813888 = (-165266018799 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS01.v.lo + (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G026082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-330532037595 : Int) * 1099511627776 = (-330532037595 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS01.v.hi + (q11LiteralS005G026082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G026082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-34939897267 : Int) * 1099511627776 = (-34939897267 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G026082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-34939897262 : Int) * 549755813888 = (-17469948631 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G026082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G026082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G026082FS03 : FS := ⟨((5342529375296458406790954785188656410161007971686586719 : Rat) / 13183575300000871058869973490215980234338992028313413281), ((-27466759165608154984148477937056065507534454568791322732144885072144581759 : Rat) / 31144230534071912022675913817105917157177481657715983515855114927855418241), ((12052553155447500088068483728216470862338685203000000000 : Rat) / 13183575300000871058869973490215980234338992028313413281), ((-14681288652495652916679611573299612425637727008665861197665010244000000000 : Rat) / 31144230534071912022675913817105917157177481657715983515855114927855418241), ⟨((-304375252789 : Rat) / 1099511627776), ((-19023453299 : Rat) / 68719476736)⟩, ⟨((142086385875 : Rat) / 1099511627776), ((35521596471 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G026082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 3 = q11LiteralS005G026082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 2 q11LiteralS005G026082FS02 q11LiteralS005G026082FS03
    q11LiteralS005G026082FS02_exact ?_
  have hBridge1 : q11LiteralS005G026082FS03.c0 = N3.frac (5342529375296458406790954785188656410161007971686586719) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS03.c1 = N3.frac (-27466759165608154984148477937056065507534454568791322732144885072144581759) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS03.s0 = N3.frac (12052553155447500088068483728216470862338685203000000000) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS03.s1 = N3.frac (-14681288652495652916679611573299612425637727008665861197665010244000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS03.v.lo = N3.frac (-304375252789) (1099511627776) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS03.v.hi = N3.frac (-19023453299) (68719476736) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS03.d.lo = N3.frac (142086385875) (1099511627776) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS03.d.hi = N3.frac (35521596471) (274877906944) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS02.c0 = N3.frac (1355999883566321888813539616756585921) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS02.c1 = N3.frac (5342529375296458406790954785188656410161007971686586719) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS02.s0 = N3.frac (-5413454982711136714400267682000000000) (5580701616649282210813539616756585921) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS02.s1 = N3.frac (12052553155447500088068483728216470862338685203000000000) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS02.v.lo = N3.frac (-165266018799) (549755813888) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS02.v.hi = N3.frac (-330532037595) (1099511627776) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS02.d.lo = N3.frac (-34939897267) (1099511627776) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS02.d.hi = N3.frac (-17469948631) (549755813888) := by simp only [q11LiteralS005G026082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (5342529375296458406790954785188656410161007971686586719 : Int) * (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) = (-19899328423213343973805741292003815858534956967702165778289770144289163518 : Int) * 2362350866541480161 * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS02.c1) = N3.frac (-19899328423213343973805741292003815858534956967702165778289770144289163518) (31144230534071912022675913817105917157177481657715983515855114927855418241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-19899328423213343973805741292003815858534956967702165778289770144289163518 : Int) * 5580701616649282210813539616756585921 - (1355999883566321888813539616756585921 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241) * (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) = (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS02.c1) - q11LiteralS005G026082FS02.c0) = N3.frac (-27466759165608154984148477937056065507534454568791322732144885072144581759) (31144230534071912022675913817105917157177481657715983515855114927855418241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (12052553155447500088068483728216470862338685203000000000 : Int) * (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) = (-44892165626169805659244374626571379788241504116998791796497515366000000000 : Int) * 2362350866541480161 * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS02.s1) = N3.frac (-44892165626169805659244374626571379788241504116998791796497515366000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-44892165626169805659244374626571379788241504116998791796497515366000000000 : Int) * 5580701616649282210813539616756585921 - (-5413454982711136714400267682000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241) * (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) = (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS02.s1) - q11LiteralS005G026082FS02.s0) = N3.frac (-14681288652495652916679611573299612425637727008665861197665010244000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (12052553155447500088068483728216470862338685203000000000 : Int) * (13183575300000871058869973490215980234338992028313413281 : Int) = (36157659466342500264205451184649412587016055609000000000 : Int) * 1 * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) = N3.frac (36157659466342500264205451184649412587016055609000000000) (13183575300000871058869973490215980234338992028313413281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (13183575300000871058869973490215980234338992028313413281 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 13183575300000871058869973490215980234338992028313413281 ≤ (5342529375296458406790954785188656410161007971686586719 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G026082FS02.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3623873584502856318039003318839335109316376764109492229121731723264 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5342529375296458406790954785188656410161007971686586719 : Int) * (16136548717 : Int) * (3623873584502856318039003318839335109316376764109492229121731723264 : Int) = (86209985536474877398746445526141024198337438948945963246588689523 : Int) * 13183575300000871058869973490215980234338992028313413281 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (86209985536474877398746445526141024198337438948945963246588689523) (3623873584502856318039003318839335109316376764109492229121731723264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3623873584502856318039003318839335109316376764109492229121731723264 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (7247747169005712636078006637678670218632753528218984458243463446528 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-165266018799 : Int) * 3623873584502856318039003318839335109316376764109492229121731723264 + (86209985536474877398746445526141024198337438948945963246588689523 : Int) * 549755813888) * (7247747169005712636078006637678670218632753528218984458243463446528 : Int) = (-2006377032295026266334087183478383783581805403992063773068424890473 : Int) * 549755813888 * 3623873584502856318039003318839335109316376764109492229121731723264 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS02.v.lo + (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-2006377032295026266334087183478383783581805403992063773068424890473) (7247747169005712636078006637678670218632753528218984458243463446528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (14495494338011425272156013275357340437265507056437968916486926893056 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (5342529375296458406790954785188656410161007971686586719 : Int) * (64546194869 : Int) * (14495494338011425272156013275357340437265507056437968916486926893056 : Int) = (344839942151242038970282240511355051578538412205944860958041344811 : Int) * 13183575300000871058869973490215980234338992028313413281 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (344839942151242038970282240511355051578538412205944860958041344811) (14495494338011425272156013275357340437265507056437968916486926893056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (14495494338011425272156013275357340437265507056437968916486926893056 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (905968396125714079509750829709833777329094191027373057280432930816 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-330532037595 : Int) * 14495494338011425272156013275357340437265507056437968916486926893056 + (344839942151242038970282240511355051578538412205944860958041344811 : Int) * 1099511627776) * (905968396125714079509750829709833777329094191027373057280432930816 : Int) = (-250797129034072454837054705960835418244235888179434347630013934649 : Int) * 1099511627776 * 14495494338011425272156013275357340437265507056437968916486926893056 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS02.v.hi + (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-250797129034072454837054705960835418244235888179434347630013934649) (905968396125714079509750829709833777329094191027373057280432930816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (13183575300000871058869973490215980234338992028313413281 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 13183575300000871058869973490215980234338992028313413281 ≤ (36157659466342500264205451184649412587016055609000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (7077878094732141246169928357108076385383548367401352010003382272 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (36157659466342500264205451184649412587016055609000000000 : Int) * (16136548717 : Int) * (7077878094732141246169928357108076385383548367401352010003382272 : Int) = (1139569987248695268204954363941524626515268716788690632134765625 : Int) * 13183575300000871058869973490215980234338992028313413281 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (1139569987248695268204954363941524626515268716788690632134765625) (7077878094732141246169928357108076385383548367401352010003382272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (7077878094732141246169928357108076385383548367401352010003382272 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (14495494338011425272156013275357340437265507056437968916486926893056 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-34939897267 : Int) * 7077878094732141246169928357108076385383548367401352010003382272 + (1139569987248695268204954363941524626515268716788690632134765625 : Int) * 1099511627776) * (14495494338011425272156013275357340437265507056437968916486926893056 : Int) = (1873206567291538769476316154493082656073763364861635799295746596973 : Int) * 1099511627776 * 7077878094732141246169928357108076385383548367401352010003382272 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (1873206567291538769476316154493082656073763364861635799295746596973) (14495494338011425272156013275357340437265507056437968916486926893056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (28311512378928564984679713428432305541534193469605408040013529088 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (36157659466342500264205451184649412587016055609000000000 : Int) * (64546194869 : Int) * (28311512378928564984679713428432305541534193469605408040013529088 : Int) = (4558279949065401501465017651594624777906093251113778262150390625 : Int) * 13183575300000871058869973490215980234338992028313413281 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (4558279949065401501465017651594624777906093251113778262150390625) (28311512378928564984679713428432305541534193469605408040013529088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (28311512378928564984679713428432305541534193469605408040013529088 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (7247747169005712636078006637678670218632753528218984458243463446528 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-17469948631 : Int) * 28311512378928564984679713428432305541534193469605408040013529088 + (4558279949065401501465017651594624777906093251113778262150390625 : Int) * 549755813888) * (7247747169005712636078006637678670218632753528218984458243463446528 : Int) = (936603283696807152721331505025818987354746339310173407523156831689 : Int) * 549755813888 * 28311512378928564984679713428432305541534193469605408040013529088 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (936603283696807152721331505025818987354746339310173407523156831689) (7247747169005712636078006637678670218632753528218984458243463446528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (7247747169005712636078006637678670218632753528218984458243463446528 : Nat) := by decide +kernel
  have hInt116 : (-304375252789 : Int) * 7247747169005712636078006637678670218632753528218984458243463446528 ≤ (-2006377032295026266334087183478383783581805403992063773068424890473 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-2006377032295026266334087183478383783581805403992063773068424890473 : Int) * 1099511627776 < ((-304375252789 : Int) + 1) * 7247747169005712636078006637678670218632753528218984458243463446528 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS02.v.lo + (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-304375252789) 1099511627776 := root129_rdn_cert (-304375252789 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (905968396125714079509750829709833777329094191027373057280432930816 : Nat) := by decide +kernel
  have hInt120 : ((-304375252784 : Int) - 1) * 905968396125714079509750829709833777329094191027373057280432930816 < (-250797129034072454837054705960835418244235888179434347630013934649 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-250797129034072454837054705960835418244235888179434347630013934649 : Int) * 1099511627776 ≤ (-304375252784 : Int) * 905968396125714079509750829709833777329094191027373057280432930816 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS02.v.hi + (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-304375252784) 1099511627776 := root129_rup_cert (-304375252784 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (14495494338011425272156013275357340437265507056437968916486926893056 : Nat) := by decide +kernel
  have hInt124 : (142086385875 : Int) * 14495494338011425272156013275357340437265507056437968916486926893056 ≤ (1873206567291538769476316154493082656073763364861635799295746596973 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1873206567291538769476316154493082656073763364861635799295746596973 : Int) * 1099511627776 < ((142086385875 : Int) + 1) * 14495494338011425272156013275357340437265507056437968916486926893056 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (142086385875) 1099511627776 := root129_rdn_cert (142086385875 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (7247747169005712636078006637678670218632753528218984458243463446528 : Nat) := by decide +kernel
  have hInt128 : ((142086385884 : Int) - 1) * 7247747169005712636078006637678670218632753528218984458243463446528 < (936603283696807152721331505025818987354746339310173407523156831689 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (936603283696807152721331505025818987354746339310173407523156831689 : Int) * 1099511627776 ≤ (142086385884 : Int) * 7247747169005712636078006637678670218632753528218984458243463446528 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (142086385884) 1099511627776 := root129_rup_cert (142086385884 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (5342529375296458406790954785188656410161007971686586719 : Int) * 13183575300000871058869973490215980234338992028313413281 = (5342529375296458406790954785188656410161007971686586719 : Int) * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS02.c1 = q11LiteralS005G026082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 = (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS02.c1) - q11LiteralS005G026082FS02.c0) = q11LiteralS005G026082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (12052553155447500088068483728216470862338685203000000000 : Int) * 13183575300000871058869973490215980234338992028313413281 = (12052553155447500088068483728216470862338685203000000000 : Int) * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS02.s1 = q11LiteralS005G026082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 = (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS02.s1) - q11LiteralS005G026082FS02.s0) = q11LiteralS005G026082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-304375252789 : Int) * 1099511627776 = (-304375252789 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS02.v.lo + (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G026082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-304375252784 : Int) * 68719476736 = (-19023453299 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS02.v.hi + (q11LiteralS005G026082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G026082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (142086385875 : Int) * 1099511627776 = (142086385875 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G026082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (142086385884 : Int) * 274877906944 = (35521596471 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G026082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G026082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G026082FS04 : FS := ⟨((-27466759165608154984148477937056065507534454568791322732144885072144581759 : Rat) / 31144230534071912022675913817105917157177481657715983515855114927855418241), ((72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Rat) / 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801), ((-14681288652495652916679611573299612425637727008665861197665010244000000000 : Rat) / 31144230534071912022675913817105917157177481657715983515855114927855418241), ((-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Rat) / 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801), ⟨((-318972772913 : Rat) / 1099511627776), ((-159486386453 : Rat) / 549755813888)⟩, ⟨((3464882425 : Rat) / 34359738368), ((27719059403 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G026082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 4 = q11LiteralS005G026082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 3 q11LiteralS005G026082FS03 q11LiteralS005G026082FS04
    q11LiteralS005G026082FS03_exact ?_
  have hBridge1 : q11LiteralS005G026082FS04.c0 = N3.frac (-27466759165608154984148477937056065507534454568791322732144885072144581759) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS04.c1 = N3.frac (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS04.s0 = N3.frac (-14681288652495652916679611573299612425637727008665861197665010244000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS04.s1 = N3.frac (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS04.v.lo = N3.frac (-318972772913) (1099511627776) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS04.v.hi = N3.frac (-159486386453) (549755813888) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS04.d.lo = N3.frac (3464882425) (34359738368) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS04.d.hi = N3.frac (27719059403) (274877906944) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS03.c0 = N3.frac (5342529375296458406790954785188656410161007971686586719) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS03.c1 = N3.frac (-27466759165608154984148477937056065507534454568791322732144885072144581759) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS03.s0 = N3.frac (12052553155447500088068483728216470862338685203000000000) (13183575300000871058869973490215980234338992028313413281) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS03.s1 = N3.frac (-14681288652495652916679611573299612425637727008665861197665010244000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS03.v.lo = N3.frac (-304375252789) (1099511627776) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS03.v.hi = N3.frac (-19023453299) (68719476736) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS03.d.lo = N3.frac (142086385875) (1099511627776) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS03.d.hi = N3.frac (35521596471) (274877906944) := by simp only [q11LiteralS005G026082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) = (102305485466312980053065727164775854739543174416144959272903647519967413120545596080281966398 : Int) * 2362350866541480161 * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS03.c1) = N3.frac (102305485466312980053065727164775854739543174416144959272903647519967413120545596080281966398) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((102305485466312980053065727164775854739543174416144959272903647519967413120545596080281966398 : Int) * 13183575300000871058869973490215980234338992028313413281 - (5342529375296458406790954785188656410161007971686586719 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) * (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) = (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS03.c1) - q11LiteralS005G026082FS03.c0) = N3.frac (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) = (54683421287841757627709039302403902676957037868664746108867335844655147749975538568000000000 : Int) * 2362350866541480161 * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS03.s1) = N3.frac (54683421287841757627709039302403902676957037868664746108867335844655147749975538568000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13183575300000871058869973490215980234338992028313413281 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((54683421287841757627709039302403902676957037868664746108867335844655147749975538568000000000 : Int) * 13183575300000871058869973490215980234338992028313413281 - (12052553155447500088068483728216470862338685203000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) * (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) = (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 * 13183575300000871058869973490215980234338992028313413281 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS03.s1) - q11LiteralS005G026082FS03.s0) = N3.frac (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) = (-58725154609982611666718446293198449702550908034663444790660040976000000000 : Int) * 1 * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) = N3.frac (-58725154609982611666718446293198449702550908034663444790660040976000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 1 < (0 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge70 : q11LiteralS005G026082FS03.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * (16551953917 : Int) * (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 : Int) = (-454628531958483552577019472299843222926043508312364080251936672281398337636206800003 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-454628531958483552577019472299843222926043508312364080251936672281398337636206800003) (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4280430451293551227186632328044302065861202412400960488226330114862733464367899082752 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-304375252789 : Int) * 34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 + (-454628531958483552577019472299843222926043508312364080251936672281398337636206800003 : Int) * 1099511627776) * (4280430451293551227186632328044302065861202412400960488226330114862733464367899082752 : Int) = (-1241770196710689281497946130075379333753703966702259666907011783493254845297987940519 : Int) * 1099511627776 * 34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS03.v.lo + (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-1241770196710689281497946130075379333753703966702259666907011783493254845297987940519) (4280430451293551227186632328044302065861202412400960488226330114862733464367899082752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * (4137988479 : Int) * (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) = (-113657132982754198352852829328923686247246860701207406420786337387313363141015554561 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-113657132982754198352852829328923686247246860701207406420786337387313363141015554561) (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-19023453299 : Int) * 8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 + (-113657132982754198352852829328923686247246860701207406420786337387313363141015554561 : Int) * 68719476736) * (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) = (-2483540393375581585036900331376376655751761520581163868099680756908654575668120462797 : Int) * 68719476736 * 8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS03.v.hi + (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-2483540393375581585036900331376376655751761520581163868099680756908654575668120462797) (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-58725154609982611666718446293198449702550908034663444790660040976000000000 : Int) * 1 < (0 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (4180107862591358620299445632855763736192580480860312976783525502795638148796776448 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-58725154609982611666718446293198449702550908034663444790660040976000000000 : Int) * (16551953917 : Int) * (4180107862591358620299445632855763736192580480860312976783525502795638148796776448 : Int) = (-118654303329239782285013462604841334230037229875031051852963709747080530150390625 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-118654303329239782285013462604841334230037229875031051852963709747080530150390625) (4180107862591358620299445632855763736192580480860312976783525502795638148796776448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (4180107862591358620299445632855763736192580480860312976783525502795638148796776448 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((142086385875 : Int) * 4180107862591358620299445632855763736192580480860312976783525502795638148796776448 + (-118654303329239782285013462604841334230037229875031051852963709747080530150390625 : Int) * 1099511627776) * (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 : Int) = (3453155104570966730174151355026695310928037697542713528209450329983654039408239745875 : Int) * 1099511627776 * 4180107862591358620299445632855763736192580480860312976783525502795638148796776448 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (3453155104570966730174151355026695310928037697542713528209450329983654039408239745875) (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1045026965647839655074861408213940934048145120215078244195881375698909537199194112 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-58725154609982611666718446293198449702550908034663444790660040976000000000 : Int) * (4137988479 : Int) * (1045026965647839655074861408213940934048145120215078244195881375698909537199194112 : Int) = (-29663575830517796077540517394779716910378007123831282615503395552289540466796875 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-29663575830517796077540517394779716910378007123831282615503395552289540466796875) (1045026965647839655074861408213940934048145120215078244195881375698909537199194112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1045026965647839655074861408213940934048145120215078244195881375698909537199194112 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((35521596471 : Int) * 1045026965647839655074861408213940934048145120215078244195881375698909537199194112 + (-29663575830517796077540517394779716910378007123831282615503395552289540466796875 : Int) * 274877906944) * (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Int) = (863288776227497489897695293724374245393797350414965442790889406604252528683734627511 : Int) * 274877906944 * 1045026965647839655074861408213940934048145120215078244195881375698909537199194112 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (863288776227497489897695293724374245393797350414965442790889406604252528683734627511) (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (4280430451293551227186632328044302065861202412400960488226330114862733464367899082752 : Nat) := by decide +kernel
  have hInt116 : (-318972772913 : Int) * 4280430451293551227186632328044302065861202412400960488226330114862733464367899082752 ≤ (-1241770196710689281497946130075379333753703966702259666907011783493254845297987940519 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1241770196710689281497946130075379333753703966702259666907011783493254845297987940519 : Int) * 1099511627776 < ((-318972772913 : Int) + 1) * 4280430451293551227186632328044302065861202412400960488226330114862733464367899082752 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS03.v.lo + (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-318972772913) 1099511627776 := root129_rdn_cert (-318972772913 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Nat) := by decide +kernel
  have hInt120 : ((-318972772906 : Int) - 1) * 8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 < (-2483540393375581585036900331376376655751761520581163868099680756908654575668120462797 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-2483540393375581585036900331376376655751761520581163868099680756908654575668120462797 : Int) * 1099511627776 ≤ (-318972772906 : Int) * 8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS03.v.hi + (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-318972772906) 1099511627776 := root129_rup_cert (-318972772906 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 : Nat) := by decide +kernel
  have hInt124 : (110876237600 : Int) * 34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 ≤ (3453155104570966730174151355026695310928037697542713528209450329983654039408239745875 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (3453155104570966730174151355026695310928037697542713528209450329983654039408239745875 : Int) * 1099511627776 < ((110876237600 : Int) + 1) * 34243443610348409817493058624354416526889619299207683905810640918901867714943192662016 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (110876237600) 1099511627776 := root129_rdn_cert (110876237600 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 : Nat) := by decide +kernel
  have hInt128 : ((110876237612 : Int) - 1) * 8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 < (863288776227497489897695293724374245393797350414965442790889406604252528683734627511 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (863288776227497489897695293724374245393797350414965442790889406604252528683734627511 : Int) * 1099511627776 ≤ (110876237612 : Int) * 8560860902587102454373264656088604131722404824801920976452660229725466928735798165504 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (110876237612) 1099511627776 := root129_rup_cert (110876237612 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 = (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS03.c1 = q11LiteralS005G026082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 = (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS03.c1) - q11LiteralS005G026082FS03.c0) = q11LiteralS005G026082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 = (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS03.s1 = q11LiteralS005G026082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 = (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS03.s1) - q11LiteralS005G026082FS03.s0) = q11LiteralS005G026082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-318972772913 : Int) * 1099511627776 = (-318972772913 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS03.v.lo + (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G026082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-318972772906 : Int) * 549755813888 = (-159486386453 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS03.v.hi + (q11LiteralS005G026082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G026082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (110876237600 : Int) * 34359738368 = (3464882425 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G026082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (110876237612 : Int) * 274877906944 = (27719059403 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G026082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G026082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G026082FS05 : FS := ⟨((72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Rat) / 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801), ((-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Rat) / 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961), ((-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Rat) / 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801), ((128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Rat) / 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961), ⟨((-161353733031 : Rat) / 549755813888), ((-322707466053 : Rat) / 1099511627776)⟩, ⟨((57058195633 : Rat) / 549755813888), ((7132274455 : Rat) / 68719476736)⟩⟩
theorem q11LiteralS005G026082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 5 = q11LiteralS005G026082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 4 q11LiteralS005G026082FS04 q11LiteralS005G026082FS05
    q11LiteralS005G026082FS04_exact ?_
  have hBridge1 : q11LiteralS005G026082FS05.c0 = N3.frac (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS05.c1 = N3.frac (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS05.s0 = N3.frac (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS05.s1 = N3.frac (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS05.v.lo = N3.frac (-161353733031) (549755813888) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS05.v.hi = N3.frac (-322707466053) (1099511627776) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS05.d.lo = N3.frac (57058195633) (549755813888) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS05.d.hi = N3.frac (7132274455) (68719476736) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS04.c0 = N3.frac (-27466759165608154984148477937056065507534454568791322732144885072144581759) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS04.c1 = N3.frac (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS04.s0 = N3.frac (-14681288652495652916679611573299612425637727008665861197665010244000000000) (31144230534071912022675913817105917157177481657715983515855114927855418241) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS04.s1 = N3.frac (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS04.v.lo = N3.frac (-318972772913) (1099511627776) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS04.v.hi = N3.frac (-159486386453) (549755813888) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS04.d.lo = N3.frac (3464882425) (34359738368) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS04.d.hi = N3.frac (27719059403) (274877906944) := by simp only [q11LiteralS005G026082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) = (-270005204718607845360989761517226894596149540252741815403032328729858287753244674502738001826890248758585630078 : Int) * 2362350866541480161 * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS04.c1) = N3.frac (-270005204718607845360989761517226894596149540252741815403032328729858287753244674502738001826890248758585630078) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-270005204718607845360989761517226894596149540252741815403032328729858287753244674502738001826890248758585630078 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 - (-27466759165608154984148477937056065507534454568791322732144885072144581759 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) * (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) = (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS04.c1) - q11LiteralS005G026082FS04.c0) = N3.frac (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) = (46850347243123330175123312882738728544310508260516803236546200736993979157057128054916572177672063190000000000 : Int) * 2362350866541480161 * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS04.s1) = N3.frac (46850347243123330175123312882738728544310508260516803236546200736993979157057128054916572177672063190000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (31144230534071912022675913817105917157177481657715983515855114927855418241 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((46850347243123330175123312882738728544310508260516803236546200736993979157057128054916572177672063190000000000 : Int) * 31144230534071912022675913817105917157177481657715983515855114927855418241 - (-14681288652495652916679611573299612425637727008665861197665010244000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) * (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) = (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 * 31144230534071912022675913817105917157177481657715983515855114927855418241 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS04.s1) - q11LiteralS005G026082FS04.s0) = N3.frac (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) = (-62891407957577568378257730147504501840208545990834300895195889510452663281326441975000000000 : Int) * 1 * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) = N3.frac (-62891407957577568378257730147504501840208545990834300895195889510452663281326441975000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 ≤ (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G026082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (80895028686270877853403507204302546573520272419934837076109713860538317645693663599406484974338442264576 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * (-3790498219 : Int) * (80895028686270877853403507204302546573520272419934837076109713860538317645693663599406484974338442264576 : Int) = (-274774819824161750261186527315026666962782318671063232213757179096825228513775108241301087324718422581 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-274774819824161750261186527315026666962782318671063232213757179096825228513775108241301087324718422581) (80895028686270877853403507204302546573520272419934837076109713860538317645693663599406484974338442264576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (80895028686270877853403507204302546573520272419934837076109713860538317645693663599406484974338442264576 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-318972772913 : Int) * 80895028686270877853403507204302546573520272419934837076109713860538317645693663599406484974338442264576 + (-274774819824161750261186527315026666962782318671063232213757179096825228513775108241301087324718422581 : Int) * 1099511627776) * (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 : Int) = (-11871375010902385221226373778079988070239862619390689384315723460840878767545232126466399897442771566947 : Int) * 1099511627776 * 80895028686270877853403507204302546573520272419934837076109713860538317645693663599406484974338442264576 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS04.v.lo + (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-11871375010902385221226373778079988070239862619390689384315723460840878767545232126466399897442771566947) (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * (-1895249109 : Int) * (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 : Int) = (-137387409875835663558293386227972384880957762460905315343134155743976472521184864358514144642288719691 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-137387409875835663558293386227972384880957762460905315343134155743976472521184864358514144642288719691) (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (631992411611491233229714900033613645105627128280740914657107139535455606606981746870363163862019080192 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-159486386453 : Int) * 40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 + (-137387409875835663558293386227972384880957762460905315343134155743976472521184864358514144642288719691 : Int) * 549755813888) * (631992411611491233229714900033613645105627128280740914657107139535455606606981746870363163862019080192 : Int) = (-185490234540759881401395476198772748612681820435239752638289678858380224060402714328054192055674914321 : Int) * 549755813888 * 40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS04.v.hi + (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-185490234540759881401395476198772748612681820435239752638289678858380224060402714328054192055674914321) (631992411611491233229714900033613645105627128280740914657107139535455606606981746870363163862019080192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-62891407957577568378257730147504501840208545990834300895195889510452663281326441975000000000 : Int) * 1 < (0 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge94 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (78999051451436404153714362504201705638203391035092614332138392441931950825872718358795395482752385024 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-62891407957577568378257730147504501840208545990834300895195889510452663281326441975000000000 : Int) * (-1895249109 : Int) * (78999051451436404153714362504201705638203391035092614332138392441931950825872718358795395482752385024 : Int) = (232802509561239055209530347723477237668250209303348107301284984326460656778537022443865137255859375 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 * 549755813888 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (232802509561239055209530347723477237668250209303348107301284984326460656778537022443865137255859375) (78999051451436404153714362504201705638203391035092614332138392441931950825872718358795395482752385024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (78999051451436404153714362504201705638203391035092614332138392441931950825872718358795395482752385024 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (2527969646445964932918859600134454580422508513122963658628428558141822426427926987481452655448076320768 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((3464882425 : Int) * 78999051451436404153714362504201705638203391035092614332138392441931950825872718358795395482752385024 + (232802509561239055209530347723477237668250209303348107301284984326460656778537022443865137255859375 : Int) * 34359738368) * (2527969646445964932918859600134454580422508513122963658628428558141822426427926987481452655448076320768 : Int) = (262373553855056623153672426267361474054231093958876317515996816802273521506121936195844747183752122425 : Int) * 34359738368 * 78999051451436404153714362504201705638203391035092614332138392441931950825872718358795395482752385024 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (262373553855056623153672426267361474054231093958876317515996816802273521506121936195844747183752122425) (2527969646445964932918859600134454580422508513122963658628428558141822426427926987481452655448076320768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (157998102902872808307428725008403411276406782070185228664276784883863901651745436717590790965504770048 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-62891407957577568378257730147504501840208545990834300895195889510452663281326441975000000000 : Int) * (-3790498219 : Int) * (157998102902872808307428725008403411276406782070185228664276784883863901651745436717590790965504770048 : Int) = (465605019245312891586204383685739104530845148763353530990918212588850785257176902859070981494140625 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (465605019245312891586204383685739104530845148763353530990918212588850785257176902859070981494140625) (157998102902872808307428725008403411276406782070185228664276784883863901651745436717590790965504770048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (157998102902872808307428725008403411276406782070185228664276784883863901651745436717590790965504770048 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (20223757171567719463350876801075636643380068104983709269027428465134579411423415899851621243584610566144 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((27719059403 : Int) * 157998102902872808307428725008403411276406782070185228664276784883863901651745436717590790965504770048 + (465605019245312891586204383685739104530845148763353530990918212588850785257176902859070981494140625 : Int) * 274877906944) * (20223757171567719463350876801075636643380068104983709269027428465134579411423415899851621243584610566144 : Int) = (2098988431076896637188571022744020119623118632554536032084059892584937103806950700851771193843344029803 : Int) * 274877906944 * 157998102902872808307428725008403411276406782070185228664276784883863901651745436717590790965504770048 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (2098988431076896637188571022744020119623118632554536032084059892584937103806950700851771193843344029803) (20223757171567719463350876801075636643380068104983709269027428465134579411423415899851621243584610566144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 : Nat) := by decide +kernel
  have hInt116 : (-322707466062 : Int) * 40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 ≤ (-11871375010902385221226373778079988070239862619390689384315723460840878767545232126466399897442771566947 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-11871375010902385221226373778079988070239862619390689384315723460840878767545232126466399897442771566947 : Int) * 1099511627776 < ((-322707466062 : Int) + 1) * 40447514343135438926701753602151273286760136209967418538054856930269158822846831799703242487169221132288 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS04.v.lo + (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-322707466062) 1099511627776 := root129_rdn_cert (-322707466062 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (631992411611491233229714900033613645105627128280740914657107139535455606606981746870363163862019080192 : Nat) := by decide +kernel
  have hInt120 : ((-322707466053 : Int) - 1) * 631992411611491233229714900033613645105627128280740914657107139535455606606981746870363163862019080192 < (-185490234540759881401395476198772748612681820435239752638289678858380224060402714328054192055674914321 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-185490234540759881401395476198772748612681820435239752638289678858380224060402714328054192055674914321 : Int) * 1099511627776 ≤ (-322707466053 : Int) * 631992411611491233229714900033613645105627128280740914657107139535455606606981746870363163862019080192 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS04.v.hi + (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-322707466053) 1099511627776 := root129_rup_cert (-322707466053 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (2527969646445964932918859600134454580422508513122963658628428558141822426427926987481452655448076320768 : Nat) := by decide +kernel
  have hInt124 : (114116391266 : Int) * 2527969646445964932918859600134454580422508513122963658628428558141822426427926987481452655448076320768 ≤ (262373553855056623153672426267361474054231093958876317515996816802273521506121936195844747183752122425 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (262373553855056623153672426267361474054231093958876317515996816802273521506121936195844747183752122425 : Int) * 1099511627776 < ((114116391266 : Int) + 1) * 2527969646445964932918859600134454580422508513122963658628428558141822426427926987481452655448076320768 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (114116391266) 1099511627776 := root129_rdn_cert (114116391266 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (20223757171567719463350876801075636643380068104983709269027428465134579411423415899851621243584610566144 : Nat) := by decide +kernel
  have hInt128 : ((114116391280 : Int) - 1) * 20223757171567719463350876801075636643380068104983709269027428465134579411423415899851621243584610566144 < (2098988431076896637188571022744020119623118632554536032084059892584937103806950700851771193843344029803 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (2098988431076896637188571022744020119623118632554536032084059892584937103806950700851771193843344029803 : Int) * 1099511627776 ≤ (114116391280 : Int) * 20223757171567719463350876801075636643380068104983709269027428465134579411423415899851621243584610566144 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (114116391280) 1099511627776 := root129_rup_cert (114116391280 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 = (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS04.c1 = q11LiteralS005G026082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 = (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS04.c1) - q11LiteralS005G026082FS04.c0) = q11LiteralS005G026082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 = (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS04.s1 = q11LiteralS005G026082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 = (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS04.s1) - q11LiteralS005G026082FS04.s0) = q11LiteralS005G026082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-322707466062 : Int) * 549755813888 = (-161353733031 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS04.v.lo + (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G026082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-322707466053 : Int) * 1099511627776 = (-322707466053 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS04.v.hi + (q11LiteralS005G026082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G026082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (114116391266 : Int) * 549755813888 = (57058195633 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G026082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (114116391280 : Int) * 68719476736 = (7132274455 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G026082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G026082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G026082FS06 : FS := ⟨((-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Rat) / 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961), ((30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Rat) / 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721), ((128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Rat) / 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961), ((-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Rat) / 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721), ⟨((-316915666041 : Rat) / 1099511627776), ((-158457833015 : Rat) / 549755813888)⟩, ⟨((37887395915 : Rat) / 549755813888), ((75774791849 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G026082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 6 = q11LiteralS005G026082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 5 q11LiteralS005G026082FS05 q11LiteralS005G026082FS06
    q11LiteralS005G026082FS05_exact ?_
  have hBridge1 : q11LiteralS005G026082FS06.c0 = N3.frac (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS06.c1 = N3.frac (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS06.s0 = N3.frac (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS06.s1 = N3.frac (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS06.v.lo = N3.frac (-316915666041) (1099511627776) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS06.v.hi = N3.frac (-158457833015) (549755813888) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS06.d.lo = N3.frac (37887395915) (549755813888) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS06.d.hi = N3.frac (75774791849) (1099511627776) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS05.c0 = N3.frac (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS05.c1 = N3.frac (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS05.s0 = N3.frac (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000) (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS05.s1 = N3.frac (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS05.v.lo = N3.frac (-161353733031) (549755813888) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS05.v.hi = N3.frac (-322707466053) (1099511627776) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS05.d.lo = N3.frac (57058195633) (549755813888) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS05.d.hi = N3.frac (7132274455) (68719476736) := by simp only [q11LiteralS005G026082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) = (434752465822875644562766394539764764406037053955321846621506008153170484856651794204552368643602561239622048748047944654921882558 : Int) * 2362350866541480161 * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS05.c1) = N3.frac (434752465822875644562766394539764764406037053955321846621506008153170484856651794204552368643602561239622048748047944654921882558) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((434752465822875644562766394539764764406037053955321846621506008153170484856651794204552368643602561239622048748047944654921882558 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 - (72490423144599754859081897200866793749252601527488867608872283471405379524272798040140983199 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) * (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) = (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS05.c1) - q11LiteralS005G026082FS05.c0) = N3.frac (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) = (-479675427156972230742968554873064684678615447099740066999813220740108740738352405507982338601580197004284654305588048308000000000 : Int) * 2362350866541480161 * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS05.s1) = N3.frac (-479675427156972230742968554873064684678615447099740066999813220740108740738352405507982338601580197004284654305588048308000000000) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-479675427156972230742968554873064684678615447099740066999813220740108740738352405507982338601580197004284654305588048308000000000 : Int) * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 - (-12578281591515513675651546029500900368041709198166860179039177902090532656265288395000000000 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) * (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) = (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 * 73573599989932406836854631550797918474491118486125594314316653126787348488227201959859016801 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS05.s1) - q11LiteralS005G026082FS05.s0) = N3.frac (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) = (772693431363603494364578664174497936019685705566242685646557417624309211465258892405699659839619427484000000000 : Int) * 1 * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) = N3.frac (772693431363603494364578664174497936019685705566242685646557417624309211465258892405699659839619427484000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 1 < (0 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge70 : q11LiteralS005G026082FS05.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * (-8624410377 : Int) * (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) = (1006653403778904479175861083235883264532491501917197930413722190635121695231373311970864678711847329401828637943893259703 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (1006653403778904479175861083235883264532491501917197930413722190635121695231373311970864678711847329401828637943893259703) (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-161353733031 : Int) * 191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 + (1006653403778904479175861083235883264532491501917197930413722190635121695231373311970864678711847329401828637943893259703 : Int) * 549755813888) * (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) = (-55082052684322347362368446728845427065617307329156282451415536740466226849718315698937861253947852195074166437297571033879 : Int) * 549755813888 * 191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS05.v.lo + (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-55082052684322347362368446728845427065617307329156282451415536740466226849718315698937861253947852195074166437297571033879) (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * (-4312205189 : Int) * (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 : Int) = (503326701947812948307421504169564022627592262318635300240202582751149966506655780333686512881255707160136881161593037371 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (503326701947812948307421504169564022627592262318635300240202582751149966506655780333686512881255707160136881161593037371) (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-322707466053 : Int) * 95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 + (503326701947812948307421504169564022627592262318635300240202582751149966506655780333686512881255707160136881161593037371 : Int) * 1099511627776) * (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Int) = (-55082052682641366025712327287678527766555130915511810718197496178101896748845956352289621312856004152659727432331913554191 : Int) * 1099511627776 * 95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS05.v.hi + (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-55082052682641366025712327287678527766555130915511810718197496178101896748845956352289621312856004152659727432331913554191) (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 ≤ (772693431363603494364578664174497936019685705566242685646557417624309211465258892405699659839619427484000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (46655869413063941348806047295213287427468591560334163446539762118880750740077081826228010934480192834267816237482377216 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (772693431363603494364578664174497936019685705566242685646557417624309211465258892405699659839619427484000000000 : Int) * (-4312205189 : Int) * (46655869413063941348806047295213287427468591560334163446539762118880750740077081826228010934480192834267816237482377216 : Int) = (-1626959289175950358465560729224589063073182961763612252089053084114251090928216645048950569499971583487165046130859375 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 * 549755813888 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-1626959289175950358465560729224589063073182961763612252089053084114251090928216645048950569499971583487165046130859375) (46655869413063941348806047295213287427468591560334163446539762118880750740077081826228010934480192834267816237482377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (46655869413063941348806047295213287427468591560334163446539762118880750740077081826228010934480192834267816237482377216 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((57058195633 : Int) * 46655869413063941348806047295213287427468591560334163446539762118880750740077081826228010934480192834267816237482377216 + (-1626959289175950358465560729224589063073182961763612252089053084114251090928216645048950569499971583487165046130859375 : Int) * 549755813888) * (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 : Int) = (6585081652606787954509607136363444890772630011891686854049553265347755874143518631374061600969344380603578850837453475313 : Int) * 549755813888 * 46655869413063941348806047295213287427468591560334163446539762118880750740077081826228010934480192834267816237482377216 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (6585081652606787954509607136363444890772630011891686854049553265347755874143518631374061600969344380603578850837453475313) (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (93311738826127882697612094590426574854937183120668326893079524237761501480154163652456021868960385668535632474964754432 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (772693431363603494364578664174497936019685705566242685646557417624309211465258892405699659839619427484000000000 : Int) * (-8624410377 : Int) * (93311738826127882697612094590426574854937183120668326893079524237761501480154163652456021868960385668535632474964754432 : Int) = (-3253918577974609002398111939716473700279911853205112343257089231877644067782063557937130195442472629943265918685546875 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-3253918577974609002398111939716473700279911853205112343257089231877644067782063557937130195442472629943265918685546875) (93311738826127882697612094590426574854937183120668326893079524237761501480154163652456021868960385668535632474964754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (93311738826127882697612094590426574854937183120668326893079524237761501480154163652456021868960385668535632474964754432 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (11943902569744368985294348107574601581431959439445545842314179102433472189459732947514370799226929365572560956795488567296 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((7132274455 : Int) * 93311738826127882697612094590426574854937183120668326893079524237761501480154163652456021868960385668535632474964754432 + (-3253918577974609002398111939716473700279911853205112343257089231877644067782063557937130195442472629943265918685546875 : Int) * 68719476736) * (11943902569744368985294348107574601581431959439445545842314179102433472189459732947514370799226929365572560956795488567296 : Int) = (823135206776222659253370035616072078251601313272007788938244091472491309558805650272532508094972716627534086740550471255 : Int) * 68719476736 * 93311738826127882697612094590426574854937183120668326893079524237761501480154163652456021868960385668535632474964754432 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (823135206776222659253370035616072078251601313272007788938244091472491309558805650272532508094972716627534086740550471255) (11943902569744368985294348107574601581431959439445545842314179102433472189459732947514370799226929365572560956795488567296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Nat) := by decide +kernel
  have hInt116 : (-316915666041 : Int) * 191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 ≤ (-55082052684322347362368446728845427065617307329156282451415536740466226849718315698937861253947852195074166437297571033879 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-55082052684322347362368446728845427065617307329156282451415536740466226849718315698937861253947852195074166437297571033879 : Int) * 1099511627776 < ((-316915666041 : Int) + 1) * 191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS05.v.lo + (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-316915666041) 1099511627776 := root129_rdn_cert (-316915666041 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 : Nat) := by decide +kernel
  have hInt120 : ((-316915666030 : Int) - 1) * 191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 < (-55082052682641366025712327287678527766555130915511810718197496178101896748845956352289621312856004152659727432331913554191 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-55082052682641366025712327287678527766555130915511810718197496178101896748845956352289621312856004152659727432331913554191 : Int) * 1099511627776 ≤ (-316915666030 : Int) * 191102441115909903764709569721193625302911351031128733477026865638935555031355727160229932787630869849160975308727817076736 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS05.v.hi + (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-316915666030) 1099511627776 := root129_rup_cert (-316915666030 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 : Nat) := by decide +kernel
  have hInt124 : (75774791830 : Int) * 95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 ≤ (6585081652606787954509607136363444890772630011891686854049553265347755874143518631374061600969344380603578850837453475313 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (6585081652606787954509607136363444890772630011891686854049553265347755874143518631374061600969344380603578850837453475313 : Int) * 1099511627776 < ((75774791830 : Int) + 1) * 95551220557954951882354784860596812651455675515564366738513432819467777515677863580114966393815434924580487654363908538368 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (75774791830) 1099511627776 := root129_rdn_cert (75774791830 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (11943902569744368985294348107574601581431959439445545842314179102433472189459732947514370799226929365572560956795488567296 : Nat) := by decide +kernel
  have hInt128 : ((75774791849 : Int) - 1) * 11943902569744368985294348107574601581431959439445545842314179102433472189459732947514370799226929365572560956795488567296 < (823135206776222659253370035616072078251601313272007788938244091472491309558805650272532508094972716627534086740550471255 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (823135206776222659253370035616072078251601313272007788938244091472491309558805650272532508094972716627534086740550471255 : Int) * 1099511627776 ≤ (75774791849 : Int) * 11943902569744368985294348107574601581431959439445545842314179102433472189459732947514370799226929365572560956795488567296 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (75774791849) 1099511627776 := root129_rup_cert (75774791849 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 = (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS05.c1 = q11LiteralS005G026082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 = (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS05.c1) - q11LiteralS005G026082FS05.c0) = q11LiteralS005G026082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 = (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS05.s1 = q11LiteralS005G026082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 = (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS05.s1) - q11LiteralS005G026082FS05.s0) = q11LiteralS005G026082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-316915666041 : Int) * 1099511627776 = (-316915666041 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS05.v.lo + (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G026082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-316915666030 : Int) * 549755813888 = (-158457833015 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS05.v.hi + (q11LiteralS005G026082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G026082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (75774791830 : Int) * 549755813888 = (37887395915 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G026082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (75774791849 : Int) * 1099511627776 = (75774791849 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G026082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G026082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G026082FS07 : FS := ⟨((30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Rat) / 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721), ((538882622563621966008367287046098658073120943948480787499552002463580153319613342900504044982388535995990359959729534220563892301146107181035534081 : Rat) / 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081), ((-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Rat) / 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721), ((806494839317747947479212850723254439476835557830932032393951434987878848082008717540287014059137516893651039420660972608581862883661078392000000000 : Rat) / 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081), ⟨((-79338903907 : Rat) / 274877906944), ((-2479340747 : Rat) / 8589934592)⟩, ⟨((117524548767 : Rat) / 1099511627776), ((58762274397 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G026082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 7 = q11LiteralS005G026082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S 6 q11LiteralS005G026082FS06 q11LiteralS005G026082FS07
    q11LiteralS005G026082FS06_exact ?_
  have hBridge1 : q11LiteralS005G026082FS07.c0 = N3.frac (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G026082FS07.c1 = N3.frac (538882622563621966008367287046098658073120943948480787499552002463580153319613342900504044982388535995990359959729534220563892301146107181035534081) (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G026082FS07.s0 = N3.frac (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G026082FS07.s1 = N3.frac (806494839317747947479212850723254439476835557830932032393951434987878848082008717540287014059137516893651039420660972608581862883661078392000000000) (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G026082FS07.v.lo = N3.frac (-79338903907) (274877906944) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G026082FS07.v.hi = N3.frac (-2479340747) (8589934592) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G026082FS07.d.lo = N3.frac (117524548767) (1099511627776) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G026082FS07.d.hi = N3.frac (58762274397) (549755813888) := by simp only [q11LiteralS005G026082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G026082FS06.c0 = N3.frac (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G026082FS06.c1 = N3.frac (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G026082FS06.s0 = N3.frac (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000) (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G026082FS06.s1 = N3.frac (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G026082FS06.v.lo = N3.frac (-316915666041) (1099511627776) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G026082FS06.v.hi = N3.frac (-158457833015) (549755813888) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G026082FS06.d.lo = N3.frac (37887395915) (549755813888) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G026082FS06.d.hi = N3.frac (75774791849) (1099511627776) := by simp only [q11LiteralS005G026082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3724701733082960322 : Int) * (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) = (-112504780435700184774174049268284030984240964843096069383982685470334897520675351763403040735316205113892579413376544143325393303707785637928931838 : Int) * 2362350866541480161 * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS06.c1) = N3.frac (-112504780435700184774174049268284030984240964843096069383982685470334897520675351763403040735316205113892579413376544143325393303707785637928931838) (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-112504780435700184774174049268284030984240964843096069383982685470334897520675351763403040735316205113892579413376544143325393303707785637928931838 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 - (-116721417438981925103244780722693022720072670066682974867178237781938248696508347050664084918445124379292815039 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) * (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) = (538882622563621966008367287046098658073120943948480787499552002463580153319613342900504044982388535995990359959729534220563892301146107181035534081 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS06.c1) - q11LiteralS005G026082FS06.c0) = N3.frac (538882622563621966008367287046098658073120943948480787499552002463580153319613342900504044982388535995990359959729534220563892301146107181035534081) (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-1862350866541480161 : Int) * (2362350866541480161 : Int) = (-3724701733082960322 : Int) * 1 * 2362350866541480161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G026082C) = N3.frac (-3724701733082960322) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-3724701733082960322 : Int) * (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) = (1525190086248605148142631442843983678298217257251246691648125141769346264254498725096257867994857261049553512365862148117018260046406887186000000000 : Int) * 2362350866541480161 * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS06.s1) = N3.frac (1525190086248605148142631442843983678298217257251246691648125141769346264254498725096257867994857261049553512365862148117018260046406887186000000000) (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1525190086248605148142631442843983678298217257251246691648125141769346264254498725096257867994857261049553512365862148117018260046406887186000000000 : Int) * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 - (128782238560600582394096444029082989336614284261040447607759569604051535244209815400949943306603237914000000000 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) * (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) = (806494839317747947479212850723254439476835557830932032393951434987878848082008717540287014059137516893651039420660972608581862883661078392000000000 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 * 173806657690793057340406057593275932324933229239039731944127984787824566439081288226798217499554875620707184961 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS06.s1) - q11LiteralS005G026082FS06.s0) = N3.frac (806494839317747947479212850723254439476835557830932032393951434987878848082008717540287014059137516893651039420660972608581862883661078392000000000) (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) = (-2866358535211721880429508022175102916963228186192142051190357672043140559844022747401525876505463955049162338414484530591000000000 : Int) * 1 * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) = N3.frac (-2866358535211721880429508022175102916963228186192142051190357672043140559844022747401525876505463955049162338414484530591000000000) (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 ≤ (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G026082FS06.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * (-5980455295 : Int) * (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 : Int) = (-180639916451132821869457458657412790998405371355316606030896916776319375996659065109069068972604136646577898284346636732697260177679622305 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-180639916451132821869457458657412790998405371355316606030896916776319375996659065109069068972604136646577898284346636732697260177679622305) (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-316915666041 : Int) * 451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 + (-180639916451132821869457458657412790998405371355316606030896916776319375996659065109069068972604136646577898284346636732697260177679622305 : Int) * 1099511627776) * (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) = (-65151887403208089162752152967272024706501005968389732314206425829701875435439632567872636703330355957104770928100843060596680050165302107933 : Int) * 1099511627776 * 451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 := by decide +kernel
  have hBridge80 : (q11LiteralS005G026082FS06.v.lo + (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-65151887403208089162752152967272024706501005968389732314206425829701875435439632567872636703330355957104770928100843060596680050165302107933) (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * (-2990227647 : Int) * (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) = (-90319958210463888840620104956031650953903581406166096220571262835868805371113156380899157022196380281973681970146251296336643925109340513 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-90319958210463888840620104956031650953903581406166096220571262835868805371113156380899157022196380281973681970146251296336643925109340513) (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (28215688585522621757467139163834911451180299485675691788250044360141978047125628213626985104435934767460266350529469165912740071829097414656 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-158457833015 : Int) * 225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 + (-90319958210463888840620104956031650953903581406166096220571262835868805371113156380899157022196380281973681970146251296336643925109340513 : Int) * 549755813888) * (28215688585522621757467139163834911451180299485675691788250044360141978047125628213626985104435934767460266350529469165912740071829097414656 : Int) = (-8143985925116841118052770707958296081595191335381454822787989092297356740964963898656093593221795385648988013741352569725256238975325851791 : Int) * 549755813888 * 225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 := by decide +kernel
  have hBridge90 : (q11LiteralS005G026082FS06.v.hi + (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-8143985925116841118052770707958296081595191335381454822787989092297356740964963898656093593221795385648988013741352569725256238975325851791) (28215688585522621757467139163834911451180299485675691788250044360141978047125628213626985104435934767460266350529469165912740071829097414656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-2866358535211721880429508022175102916963228186192142051190357672043140559844022747401525876505463955049162338414484530591000000000 : Int) * 1 < (0 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge94 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (440870134148790964960424049434920491424692179463682684191406943127218406986337940837921642256811480741566661727022955717386563622329647104 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-2866358535211721880429508022175102916963228186192142051190357672043140559844022747401525876505463955049162338414484530591000000000 : Int) * (-2990227647 : Int) * (440870134148790964960424049434920491424692179463682684191406943127218406986337940837921642256811480741566661727022955717386563622329647104 : Int) = (16740360426180690947920201411164612924558183993596497686759173380394448981938778958939336105297941533105411071324534743412159080814453125 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 * 549755813888 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (16740360426180690947920201411164612924558183993596497686759173380394448981938778958939336105297941533105411071324534743412159080814453125) (440870134148790964960424049434920491424692179463682684191406943127218406986337940837921642256811480741566661727022955717386563622329647104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (440870134148790964960424049434920491424692179463682684191406943127218406986337940837921642256811480741566661727022955717386563622329647104 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((37887395915 : Int) * 440870134148790964960424049434920491424692179463682684191406943127218406986337940837921642256811480741566661727022955717386563622329647104 + (16740360426180690947920201411164612924558183993596497686759173380394448981938778958939336105297941533105411071324534743412159080814453125 : Int) * 549755813888) * (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Int) = (24127337886456248446791007011104424105434346380229736665208214091071548425322430207648135870431796268221491640274805942183008740440960524715 : Int) * 549755813888 * 440870134148790964960424049434920491424692179463682684191406943127218406986337940837921642256811480741566661727022955717386563622329647104 := by decide +kernel
  have hBridge104 : (q11LiteralS005G026082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (24127337886456248446791007011104424105434346380229736665208214091071548425322430207648135870431796268221491640274805942183008740440960524715) (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (881740268297581929920848098869840982849384358927365368382813886254436813972675881675843284513622961483133323454045911434773127244659294208 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-2866358535211721880429508022175102916963228186192142051190357672043140559844022747401525876505463955049162338414484530591000000000 : Int) * (-5980455295 : Int) * (881740268297581929920848098869840982849384358927365368382813886254436813972675881675843284513622961483133323454045911434773127244659294208 : Int) = (33480720857959738409925797120043108704927115871886800424674874204520065292086816823824029139114488293760556429854464679040108260439453125 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (33480720857959738409925797120043108704927115871886800424674874204520065292086816823824029139114488293760556429854464679040108260439453125) (881740268297581929920848098869840982849384358927365368382813886254436813972675881675843284513622961483133323454045911434773127244659294208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (881740268297581929920848098869840982849384358927365368382813886254436813972675881675843284513622961483133323454045911434773127244659294208 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((75774791849 : Int) * 881740268297581929920848098869840982849384358927365368382813886254436813972675881675843284513622961483133323454045911434773127244659294208 + (33480720857959738409925797120043108704927115871886800424674874204520065292086816823824029139114488293760556429854464679040108260439453125 : Int) * 1099511627776) * (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 : Int) = (48254675783580109288517680430897746210260040666561870421525857873268705773008254619968439764946183229959261684500940273465546537251163165129 : Int) * 1099511627776 * 881740268297581929920848098869840982849384358927365368382813886254436813972675881675843284513622961483133323454045911434773127244659294208 := by decide +kernel
  have hBridge114 : (q11LiteralS005G026082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (48254675783580109288517680430897746210260040666561870421525857873268705773008254619968439764946183229959261684500940273465546537251163165129) (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Nat) := by decide +kernel
  have hInt116 : (-317355615628 : Int) * 225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 ≤ (-65151887403208089162752152967272024706501005968389732314206425829701875435439632567872636703330355957104770928100843060596680050165302107933 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-65151887403208089162752152967272024706501005968389732314206425829701875435439632567872636703330355957104770928100843060596680050165302107933 : Int) * 1099511627776 < ((-317355615628 : Int) + 1) * 225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G026082FS06.v.lo + (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-317355615628) 1099511627776 := root129_rdn_cert (-317355615628 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (28215688585522621757467139163834911451180299485675691788250044360141978047125628213626985104435934767460266350529469165912740071829097414656 : Nat) := by decide +kernel
  have hInt120 : ((-317355615616 : Int) - 1) * 28215688585522621757467139163834911451180299485675691788250044360141978047125628213626985104435934767460266350529469165912740071829097414656 < (-8143985925116841118052770707958296081595191335381454822787989092297356740964963898656093593221795385648988013741352569725256238975325851791 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-8143985925116841118052770707958296081595191335381454822787989092297356740964963898656093593221795385648988013741352569725256238975325851791 : Int) * 1099511627776 ≤ (-317355615616 : Int) * 28215688585522621757467139163834911451180299485675691788250044360141978047125628213626985104435934767460266350529469165912740071829097414656 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G026082FS06.v.hi + (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-317355615616) 1099511627776 := root129_rup_cert (-317355615616 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 : Nat) := by decide +kernel
  have hInt124 : (117524548767 : Int) * 225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 ≤ (24127337886456248446791007011104424105434346380229736665208214091071548425322430207648135870431796268221491640274805942183008740440960524715 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (24127337886456248446791007011104424105434346380229736665208214091071548425322430207648135870431796268221491640274805942183008740440960524715 : Int) * 1099511627776 < ((117524548767 : Int) + 1) * 225725508684180974059737113310679291609442395885405534306000354881135824377005025709015880835487478139682130804235753327301920574632779317248 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G026082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (117524548767) 1099511627776 := root129_rdn_cert (117524548767 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 : Nat) := by decide +kernel
  have hInt128 : ((117524548794 : Int) - 1) * 451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 < (48254675783580109288517680430897746210260040666561870421525857873268705773008254619968439764946183229959261684500940273465546537251163165129 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (48254675783580109288517680430897746210260040666561870421525857873268705773008254619968439764946183229959261684500940273465546537251163165129 : Int) * 1099511627776 ≤ (117524548794 : Int) * 451451017368361948119474226621358583218884791770811068612000709762271648754010051418031761670974956279364261608471506654603841149265558634496 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G026082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (117524548794) 1099511627776 := root129_rup_cert (117524548794 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 = (30205044188217248745349489090598208542984413589754391104581765254432752347270754928211376082630534344054134140023972327460941279 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge134 : q11LiteralS005G026082FS06.c1 = q11LiteralS005G026082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (538882622563621966008367287046098658073120943948480787499552002463580153319613342900504044982388535995990359959729534220563892301146107181035534081 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 = (538882622563621966008367287046098658073120943948480787499552002463580153319613342900504044982388535995990359959729534220563892301146107181035534081 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS06.c1) - q11LiteralS005G026082FS06.c0) = q11LiteralS005G026082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 = (-409479790744531697204215431739300416709032598027448864455765381720448651406288963914503696643637707864166048344926361513000000000 : Int) * 410592308406523396224178419853486578375745731837751981049223750016855454990955014562161306158463918363271897404476027672539058721 := by decide +kernel
  have hBridge142 : q11LiteralS005G026082FS06.s1 = q11LiteralS005G026082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (806494839317747947479212850723254439476835557830932032393951434987878848082008717540287014059137516893651039420660972608581862883661078392000000000 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 = (806494839317747947479212850723254439476835557830932032393951434987878848082008717540287014059137516893651039420660972608581862883661078392000000000 : Int) * 969963095559417214380774962317130534420311311872955081295418083056688623778857245300194947264014819341884003454962419741813771373146107181035534081 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G026082C) * q11LiteralS005G026082FS06.s1) - q11LiteralS005G026082FS06.s0) = q11LiteralS005G026082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-317355615628 : Int) * 274877906944 = (-79338903907 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G026082FS06.v.lo + (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G026082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-317355615616 : Int) * 8589934592 = (-2479340747 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G026082FS06.v.hi + (q11LiteralS005G026082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G026082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (117524548767 : Int) * 1099511627776 = (117524548767 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G026082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G026082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (117524548794 : Int) * 549755813888 = (58762274397 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G026082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G026082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G026082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
