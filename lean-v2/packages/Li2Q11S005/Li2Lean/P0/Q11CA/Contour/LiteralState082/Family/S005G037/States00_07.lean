/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.LiteralCoordinates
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

def q11LiteralS005G037082FS00 : FS := ⟨((1 : Rat) / 1), ((-164963117581189601 : Rat) / 166213117581189601), ((0 : Rat) / 1), ((20346259950000000 : Rat) / 166213117581189601), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G037082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 0 = q11LiteralS005G037082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S q11LiteralS005G037082FS00 ?_
  have hBridge1 : q11LiteralS005G037082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS00.c1 = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS00.s1 = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G037082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-164963117581189601 : Int) * 166213117581189601 = (-164963117581189601 : Int) * 166213117581189601 := by decide +kernel
  have hBridge21 : q11LiteralS005G037082C = q11LiteralS005G037082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G037082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20346259950000000 : Int) * 166213117581189601 = (20346259950000000 : Int) * 166213117581189601 := by decide +kernel
  have hBridge29 : q11LiteralS005G037082S = q11LiteralS005G037082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G037082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G037082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G037082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G037082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G037082FS01 : FS := ⟨((-164963117581189601 : Rat) / 166213117581189601), ((26798859868152411633173986310539201 : Rat) / 27626800456058359638173986310539201), ((20346259950000000 : Rat) / 166213117581189601), ((-6712764944938597704365559900000000 : Rat) / 27626800456058359638173986310539201), ⟨((-467303229735 : Rat) / 1099511627776), ((-116825807433 : Rat) / 274877906944)⟩, ⟨((57636356095 : Rat) / 1099511627776), ((57636356097 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G037082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 1 = q11LiteralS005G037082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 0 q11LiteralS005G037082FS00 q11LiteralS005G037082FS01
    q11LiteralS005G037082FS00_exact ?_
  have hBridge1 : q11LiteralS005G037082FS01.c0 = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS01.c1 = N3.frac (26798859868152411633173986310539201) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS01.s0 = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS01.s1 = N3.frac (-6712764944938597704365559900000000) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS01.v.lo = N3.frac (-467303229735) (1099511627776) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS01.v.hi = N3.frac (-116825807433) (274877906944) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS01.d.lo = N3.frac (57636356095) (1099511627776) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS01.d.hi = N3.frac (57636356097) (1099511627776) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS00.c1 = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS00.s1 = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G037082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (-164963117581189601 : Int) * (27626800456058359638173986310539201 : Int) = (54425660324210771271347972621078402 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS00.c1) = N3.frac (54425660324210771271347972621078402) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((54425660324210771271347972621078402 : Int) * 1 - (1 : Int) * 27626800456058359638173986310539201) * (27626800456058359638173986310539201 : Int) = (26798859868152411633173986310539201 : Int) * 27626800456058359638173986310539201 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS00.c1) - q11LiteralS005G037082FS00.c0) = N3.frac (26798859868152411633173986310539201) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (20346259950000000 : Int) * (27626800456058359638173986310539201 : Int) = (-6712764944938597704365559900000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS00.s1) = N3.frac (-6712764944938597704365559900000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-6712764944938597704365559900000000 : Int) * 1 - (0 : Int) * 27626800456058359638173986310539201) * (27626800456058359638173986310539201 : Int) = (-6712764944938597704365559900000000 : Int) * 27626800456058359638173986310539201 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS00.s1) - q11LiteralS005G037082FS00.s0) = N3.frac (-6712764944938597704365559900000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (20346259950000000 : Int) * (166213117581189601 : Int) = (20346259950000000 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) = N3.frac (20346259950000000) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-164963117581189601 : Int) * 1 < (0 : Int) * 166213117581189601 := by decide +kernel
  have hBridge70 : q11LiteralS005G037082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (6301836395497153863241170944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-164963117581189601 : Int) * (470844197229 : Int) * (6301836395497153863241170944 : Int) = (-2678342298962357031506476401 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-2678342298962357031506476401) (6301836395497153863241170944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (6301836395497153863241170944 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6301836395497153863241170944 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 6301836395497153863241170944 + (-2678342298962357031506476401 : Int) * 1) * (6301836395497153863241170944 : Int) = (-2678342298962357031506476401 : Int) * 1 * 6301836395497153863241170944 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS00.v.lo + (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-2678342298962357031506476401) (6301836395497153863241170944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (182753255469417462033993957376 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-164963117581189601 : Int) * (470844197227 : Int) * (182753255469417462033993957376 : Int) = (-77671926669578427678525436427 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-77671926669578427678525436427) (182753255469417462033993957376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (182753255469417462033993957376 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (182753255469417462033993957376 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 182753255469417462033993957376 + (-77671926669578427678525436427 : Int) * 1) * (182753255469417462033993957376 : Int) = (-77671926669578427678525436427 : Int) * 1 * 182753255469417462033993957376 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS00.v.hi + (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-77671926669578427678525436427) (182753255469417462033993957376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 166213117581189601 ≤ (20346259950000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (20346259950000000 : Int) * (470844197227 : Int) * (1427759808354823922140577792 : Int) = (74843112755700087176953125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (74843112755700087176953125) (1427759808354823922140577792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 1427759808354823922140577792 + (74843112755700087176953125 : Int) * 1) * (1427759808354823922140577792 : Int) = (74843112755700087176953125 : Int) * 1 * 1427759808354823922140577792 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (74843112755700087176953125) (1427759808354823922140577792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (49233096839821514556571648 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (20346259950000000 : Int) * (470844197229 : Int) * (49233096839821514556571648 : Int) = (2580796991586827499609375 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (2580796991586827499609375) (49233096839821514556571648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (49233096839821514556571648 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (49233096839821514556571648 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 49233096839821514556571648 + (2580796991586827499609375 : Int) * 1) * (49233096839821514556571648 : Int) = (2580796991586827499609375 : Int) * 1 * 49233096839821514556571648 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (2580796991586827499609375) (49233096839821514556571648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (6301836395497153863241170944 : Nat) := by decide +kernel
  have hInt116 : (-467303229735 : Int) * 6301836395497153863241170944 ≤ (-2678342298962357031506476401 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-2678342298962357031506476401 : Int) * 1099511627776 < ((-467303229735 : Int) + 1) * 6301836395497153863241170944 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS00.v.lo + (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-467303229735) 1099511627776 := root129_rdn_cert (-467303229735 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (182753255469417462033993957376 : Nat) := by decide +kernel
  have hInt120 : ((-467303229732 : Int) - 1) * 182753255469417462033993957376 < (-77671926669578427678525436427 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-77671926669578427678525436427 : Int) * 1099511627776 ≤ (-467303229732 : Int) * 182753255469417462033993957376 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS00.v.hi + (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-467303229732) 1099511627776 := root129_rup_cert (-467303229732 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1427759808354823922140577792 : Nat) := by decide +kernel
  have hInt124 : (57636356095 : Int) * 1427759808354823922140577792 ≤ (74843112755700087176953125 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (74843112755700087176953125 : Int) * 1099511627776 < ((57636356095 : Int) + 1) * 1427759808354823922140577792 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (57636356095) 1099511627776 := root129_rdn_cert (57636356095 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (49233096839821514556571648 : Nat) := by decide +kernel
  have hInt128 : ((57636356097 : Int) - 1) * 49233096839821514556571648 < (2580796991586827499609375 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (2580796991586827499609375 : Int) * 1099511627776 ≤ (57636356097 : Int) * 49233096839821514556571648 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (57636356097) 1099511627776 := root129_rup_cert (57636356097 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-164963117581189601 : Int) * 166213117581189601 = (-164963117581189601 : Int) * 166213117581189601 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS00.c1 = q11LiteralS005G037082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (26798859868152411633173986310539201 : Int) * 27626800456058359638173986310539201 = (26798859868152411633173986310539201 : Int) * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS00.c1) - q11LiteralS005G037082FS00.c0) = q11LiteralS005G037082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (20346259950000000 : Int) * 166213117581189601 = (20346259950000000 : Int) * 166213117581189601 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS00.s1 = q11LiteralS005G037082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-6712764944938597704365559900000000 : Int) * 27626800456058359638173986310539201 = (-6712764944938597704365559900000000 : Int) * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS00.s1) - q11LiteralS005G037082FS00.s0) = q11LiteralS005G037082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-467303229735 : Int) * 1099511627776 = (-467303229735 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS00.v.lo + (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G037082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-467303229732 : Int) * 274877906944 = (-116825807433 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS00.v.hi + (q11LiteralS005G037082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G037082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (57636356095 : Int) * 1099511627776 = (57636356095 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G037082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (57636356097 : Int) * 1099511627776 = (57636356097 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G037082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G037082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G037082FS02 : FS := ⟨((26798859868152411633173986310539201 : Rat) / 27626800456058359638173986310539201), ((-4284243810918881382420359177821328010051257324048801 : Rat) / 4591936632594890623331066523814894021301257324048801), ((-6712764944938597704365559900000000 : Rat) / 27626800456058359638173986310539201), ((1652615202147845324184799806905916024633899850000000 : Rat) / 4591936632594890623331066523814894021301257324048801), ⟨((-304994168923 : Rat) / 1099511627776), ((-152497084459 : Rat) / 549755813888)⟩, ⟨((-23676250415 : Rat) / 1099511627776), ((-23676250411 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G037082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 2 = q11LiteralS005G037082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 1 q11LiteralS005G037082FS01 q11LiteralS005G037082FS02
    q11LiteralS005G037082FS01_exact ?_
  have hBridge1 : q11LiteralS005G037082FS02.c0 = N3.frac (26798859868152411633173986310539201) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS02.c1 = N3.frac (-4284243810918881382420359177821328010051257324048801) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS02.s0 = N3.frac (-6712764944938597704365559900000000) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS02.s1 = N3.frac (1652615202147845324184799806905916024633899850000000) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS02.v.lo = N3.frac (-304994168923) (1099511627776) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS02.v.hi = N3.frac (-152497084459) (549755813888) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS02.d.lo = N3.frac (-23676250415) (1099511627776) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS02.d.hi = N3.frac (-23676250411) (1099511627776) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS01.c0 = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS01.c1 = N3.frac (26798859868152411633173986310539201) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS01.s0 = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS01.s1 = N3.frac (-6712764944938597704365559900000000) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS01.v.lo = N3.frac (-467303229735) (1099511627776) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS01.v.hi = N3.frac (-116825807433) (274877906944) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS01.d.lo = N3.frac (57636356095) (1099511627776) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS01.d.hi = N3.frac (57636356097) (1099511627776) := by simp only [q11LiteralS005G037082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (26798859868152411633173986310539201 : Int) * (4591936632594890623331066523814894021301257324048801 : Int) = (-8841646942943699056203708218748048030102514648097602 : Int) * 166213117581189601 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS01.c1) = N3.frac (-8841646942943699056203708218748048030102514648097602) (4591936632594890623331066523814894021301257324048801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-8841646942943699056203708218748048030102514648097602 : Int) * 166213117581189601 - (-164963117581189601 : Int) * 4591936632594890623331066523814894021301257324048801) * (4591936632594890623331066523814894021301257324048801 : Int) = (-4284243810918881382420359177821328010051257324048801 : Int) * 4591936632594890623331066523814894021301257324048801 * 166213117581189601 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS01.c1) - q11LiteralS005G037082FS01.c0) = N3.frac (-4284243810918881382420359177821328010051257324048801) (4591936632594890623331066523814894021301257324048801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (-6712764944938597704365559900000000 : Int) * (4591936632594890623331066523814894021301257324048801 : Int) = (2214717265813587261753675675707888032845199800000000 : Int) * 166213117581189601 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS01.s1) = N3.frac (2214717265813587261753675675707888032845199800000000) (4591936632594890623331066523814894021301257324048801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2214717265813587261753675675707888032845199800000000 : Int) * 166213117581189601 - (20346259950000000 : Int) * 4591936632594890623331066523814894021301257324048801) * (4591936632594890623331066523814894021301257324048801 : Int) = (1652615202147845324184799806905916024633899850000000 : Int) * 4591936632594890623331066523814894021301257324048801 * 166213117581189601 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS01.s1) - q11LiteralS005G037082FS01.s0) = N3.frac (1652615202147845324184799806905916024633899850000000) (4591936632594890623331066523814894021301257324048801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-6712764944938597704365559900000000 : Int) * (27626800456058359638173986310539201 : Int) = (-13425529889877195408731119800000000 : Int) * 1 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) = N3.frac (-13425529889877195408731119800000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (27626800456058359638173986310539201 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 27626800456058359638173986310539201 ≤ (26798859868152411633173986310539201 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G037082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3796998542460433270827637259574962189471055872 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26798859868152411633173986310539201 : Int) * (20915442193 : Int) * (3796998542460433270827637259574962189471055872 : Int) = (560510004410649367227191231789456005175907793 : Int) * 27626800456058359638173986310539201 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (560510004410649367227191231789456005175907793) (3796998542460433270827637259574962189471055872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3796998542460433270827637259574962189471055872 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (30375988339683466166621098076599697515768446976 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-467303229735 : Int) * 3796998542460433270827637259574962189471055872 + (560510004410649367227191231789456005175907793 : Int) * 1099511627776) * (30375988339683466166621098076599697515768446976 : Int) = (-8426013045075247468747339946458997255219079391 : Int) * 1099511627776 * 3796998542460433270827637259574962189471055872 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS01.v.lo + (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-8426013045075247468747339946458997255219079391) (30375988339683466166621098076599697515768446976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (30375988339683466166621098076599697515768446976 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (26798859868152411633173986310539201 : Int) * (167323537545 : Int) * (30375988339683466166621098076599697515768446976 : Int) = (4484080035311993797685682265948822027717801545 : Int) * 27626800456058359638173986310539201 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (4484080035311993797685682265948822027717801545) (30375988339683466166621098076599697515768446976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (30375988339683466166621098076599697515768446976 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (30375988339683466166621098076599697515768446976 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-116825807433 : Int) * 30375988339683466166621098076599697515768446976 + (4484080035311993797685682265948822027717801545 : Int) * 274877906944) * (30375988339683466166621098076599697515768446976 : Int) = (-8426013044965568207511012455911301309976922587 : Int) * 274877906944 * 30375988339683466166621098076599697515768446976 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS01.v.hi + (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-8426013044965568207511012455911301309976922587) (30375988339683466166621098076599697515768446976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (27626800456058359638173986310539201 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-13425529889877195408731119800000000 : Int) * 1 < (0 : Int) * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (59328102225944269856681832180858784210485248 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-13425529889877195408731119800000000 : Int) * (167323537545 : Int) * (59328102225944269856681832180858784210485248 : Int) = (-4387513973809348869945553016924204865234375 : Int) * 27626800456058359638173986310539201 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-4387513973809348869945553016924204865234375) (59328102225944269856681832180858784210485248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (59328102225944269856681832180858784210485248 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (30375988339683466166621098076599697515768446976 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((57636356095 : Int) * 59328102225944269856681832180858784210485248 + (-4387513973809348869945553016924204865234375 : Int) * 1099511627776) * (30375988339683466166621098076599697515768446976 : Int) = (-654099045739498605204751914105300250707219905 : Int) * 1099511627776 * 59328102225944269856681832180858784210485248 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-654099045739498605204751914105300250707219905) (30375988339683466166621098076599697515768446976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (7416012778243033732085229022607348026310656 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-13425529889877195408731119800000000 : Int) * (20915442193 : Int) * (7416012778243033732085229022607348026310656 : Int) = (-548439246722890891484923327455190862109375 : Int) * 27626800456058359638173986310539201 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-548439246722890891484923327455190862109375) (7416012778243033732085229022607348026310656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (7416012778243033732085229022607348026310656 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (30375988339683466166621098076599697515768446976 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((57636356097 : Int) * 7416012778243033732085229022607348026310656 + (-548439246722890891484923327455190862109375 : Int) * 1099511627776) * (30375988339683466166621098076599697515768446976 : Int) = (-654099045670819474402757999420221158286141503 : Int) * 1099511627776 * 7416012778243033732085229022607348026310656 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-654099045670819474402757999420221158286141503) (30375988339683466166621098076599697515768446976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (30375988339683466166621098076599697515768446976 : Nat) := by decide +kernel
  have hInt116 : (-304994168923 : Int) * 30375988339683466166621098076599697515768446976 ≤ (-8426013045075247468747339946458997255219079391 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-8426013045075247468747339946458997255219079391 : Int) * 1099511627776 < ((-304994168923 : Int) + 1) * 30375988339683466166621098076599697515768446976 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS01.v.lo + (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-304994168923) 1099511627776 := root129_rdn_cert (-304994168923 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (30375988339683466166621098076599697515768446976 : Nat) := by decide +kernel
  have hInt120 : ((-304994168918 : Int) - 1) * 30375988339683466166621098076599697515768446976 < (-8426013044965568207511012455911301309976922587 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-8426013044965568207511012455911301309976922587 : Int) * 1099511627776 ≤ (-304994168918 : Int) * 30375988339683466166621098076599697515768446976 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS01.v.hi + (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-304994168918) 1099511627776 := root129_rup_cert (-304994168918 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (30375988339683466166621098076599697515768446976 : Nat) := by decide +kernel
  have hInt124 : (-23676250415 : Int) * 30375988339683466166621098076599697515768446976 ≤ (-654099045739498605204751914105300250707219905 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-654099045739498605204751914105300250707219905 : Int) * 1099511627776 < ((-23676250415 : Int) + 1) * 30375988339683466166621098076599697515768446976 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-23676250415) 1099511627776 := root129_rdn_cert (-23676250415 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (30375988339683466166621098076599697515768446976 : Nat) := by decide +kernel
  have hInt128 : ((-23676250411 : Int) - 1) * 30375988339683466166621098076599697515768446976 < (-654099045670819474402757999420221158286141503 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-654099045670819474402757999420221158286141503 : Int) * 1099511627776 ≤ (-23676250411 : Int) * 30375988339683466166621098076599697515768446976 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-23676250411) 1099511627776 := root129_rup_cert (-23676250411 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (26798859868152411633173986310539201 : Int) * 27626800456058359638173986310539201 = (26798859868152411633173986310539201 : Int) * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS01.c1 = q11LiteralS005G037082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-4284243810918881382420359177821328010051257324048801 : Int) * 4591936632594890623331066523814894021301257324048801 = (-4284243810918881382420359177821328010051257324048801 : Int) * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS01.c1) - q11LiteralS005G037082FS01.c0) = q11LiteralS005G037082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-6712764944938597704365559900000000 : Int) * 27626800456058359638173986310539201 = (-6712764944938597704365559900000000 : Int) * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS01.s1 = q11LiteralS005G037082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1652615202147845324184799806905916024633899850000000 : Int) * 4591936632594890623331066523814894021301257324048801 = (1652615202147845324184799806905916024633899850000000 : Int) * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS01.s1) - q11LiteralS005G037082FS01.s0) = q11LiteralS005G037082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-304994168923 : Int) * 1099511627776 = (-304994168923 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS01.v.lo + (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G037082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-304994168918 : Int) * 549755813888 = (-152497084459 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS01.v.hi + (q11LiteralS005G037082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G037082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-23676250415 : Int) * 1099511627776 = (-23676250415 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G037082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-23676250411 : Int) * 1099511627776 = (-23676250411 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G037082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G037082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G037082FS03 : FS := ⟨((-4284243810918881382420359177821328010051257324048801 : Rat) / 4591936632594890623331066523814894021301257324048801), ((673117677026873398753739609538162929822056483465617499284967357718401 : Rat) / 763240103438866388093037565870052110185581629946593519284967357718401), ((1652615202147845324184799806905916024633899850000000 : Rat) / 4591936632594890623331066523814894021301257324048801), ((-359788894174510638424180615145198497551102376357753166527279800000000 : Rat) / 763240103438866388093037565870052110185581629946593519284967357718401), ⟨((-45651912991 : Rat) / 137438953472), ((-182607651961 : Rat) / 549755813888)⟩, ⟨((46013315065 : Rat) / 1099511627776), ((46013315071 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G037082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 3 = q11LiteralS005G037082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 2 q11LiteralS005G037082FS02 q11LiteralS005G037082FS03
    q11LiteralS005G037082FS02_exact ?_
  have hBridge1 : q11LiteralS005G037082FS03.c0 = N3.frac (-4284243810918881382420359177821328010051257324048801) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS03.c1 = N3.frac (673117677026873398753739609538162929822056483465617499284967357718401) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS03.s0 = N3.frac (1652615202147845324184799806905916024633899850000000) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS03.s1 = N3.frac (-359788894174510638424180615145198497551102376357753166527279800000000) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS03.v.lo = N3.frac (-45651912991) (137438953472) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS03.v.hi = N3.frac (-182607651961) (549755813888) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS03.d.lo = N3.frac (46013315065) (1099511627776) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS03.d.hi = N3.frac (46013315071) (1099511627776) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS02.c0 = N3.frac (26798859868152411633173986310539201) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS02.c1 = N3.frac (-4284243810918881382420359177821328010051257324048801) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS02.s0 = N3.frac (-6712764944938597704365559900000000) (27626800456058359638173986310539201) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS02.s1 = N3.frac (1652615202147845324184799806905916024633899850000000) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS02.v.lo = N3.frac (-304994168923) (1099511627776) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS02.v.hi = N3.frac (-152497084459) (549755813888) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS02.d.lo = N3.frac (-23676250415) (1099511627776) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS02.d.hi = N3.frac (-23676250411) (1099511627776) := by simp only [q11LiteralS005G037082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (-4284243810918881382420359177821328010051257324048801 : Int) * (763240103438866388093037565870052110185581629946593519284967357718401 : Int) = (1413484431054190516103991136496361004904256826791967013569934715436802 : Int) * 166213117581189601 * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS02.c1) = N3.frac (1413484431054190516103991136496361004904256826791967013569934715436802) (763240103438866388093037565870052110185581629946593519284967357718401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1413484431054190516103991136496361004904256826791967013569934715436802 : Int) * 27626800456058359638173986310539201 - (26798859868152411633173986310539201 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401) * (763240103438866388093037565870052110185581629946593519284967357718401 : Int) = (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS02.c1) - q11LiteralS005G037082FS02.c0) = N3.frac (673117677026873398753739609538162929822056483465617499284967357718401) (763240103438866388093037565870052110185581629946593519284967357718401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (1652615202147845324184799806905916024633899850000000 : Int) * (763240103438866388093037565870052110185581629946593519284967357718401 : Int) = (-545241111816752858908481254281754966408766564036629749790919700000000 : Int) * 166213117581189601 * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS02.s1) = N3.frac (-545241111816752858908481254281754966408766564036629749790919700000000) (763240103438866388093037565870052110185581629946593519284967357718401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-545241111816752858908481254281754966408766564036629749790919700000000 : Int) * 27626800456058359638173986310539201 - (-6712764944938597704365559900000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401) * (763240103438866388093037565870052110185581629946593519284967357718401 : Int) = (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS02.s1) - q11LiteralS005G037082FS02.s0) = N3.frac (-359788894174510638424180615145198497551102376357753166527279800000000) (763240103438866388093037565870052110185581629946593519284967357718401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (1652615202147845324184799806905916024633899850000000 : Int) * (4591936632594890623331066523814894021301257324048801 : Int) = (4957845606443535972554399420717748073901699550000000 : Int) * 1 * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) = N3.frac (4957845606443535972554399420717748073901699550000000) (4591936632594890623331066523814894021301257324048801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (4591936632594890623331066523814894021301257324048801 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-4284243810918881382420359177821328010051257324048801 : Int) * 1 < (0 : Int) * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge70 : q11LiteralS005G037082FS02.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (388375978580665557541493864380758153436451989080026084490084352 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-4284243810918881382420359177821328010051257324048801 : Int) * (64546194869 : Int) * (388375978580665557541493864380758153436451989080026084490084352 : Int) = (-21271664298913639050861585720356004661625880455116722262446313 : Int) * 4591936632594890623331066523814894021301257324048801 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (-21271664298913639050861585720356004661625880455116722262446313) (388375978580665557541493864380758153436451989080026084490084352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (388375978580665557541493864380758153436451989080026084490084352 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (24273498661291597346343366523797384589778249317501630280630272 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-304994168923 : Int) * 388375978580665557541493864380758153436451989080026084490084352 + (-21271664298913639050861585720356004661625880455116722262446313 : Int) * 1099511627776) * (24273498661291597346343366523797384589778249317501630280630272 : Int) = (-8062718908130938299327618666744126202486706165768020922602949 : Int) * 1099511627776 * 388375978580665557541493864380758153436451989080026084490084352 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS02.v.lo + (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-8062718908130938299327618666744126202486706165768020922602949) (24273498661291597346343366523797384589778249317501630280630272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1262221930387163062009855059237463998668468964510084774592774144 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-4284243810918881382420359177821328010051257324048801 : Int) * (16136548717 : Int) * (1262221930387163062009855059237463998668468964510084774592774144 : Int) = (-69132908970398265962570433245551925355828779476616533021938317 : Int) * 4591936632594890623331066523814894021301257324048801 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (-69132908970398265962570433245551925355828779476616533021938317) (1262221930387163062009855059237463998668468964510084774592774144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1262221930387163062009855059237463998668468964510084774592774144 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2524443860774326124019710118474927997336937929020169549185548288 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-152497084459 : Int) * 1262221930387163062009855059237463998668468964510084774592774144 + (-69132908970398265962570433245551925355828779476616533021938317 : Int) * 549755813888) * (2524443860774326124019710118474927997336937929020169549185548288 : Int) = (-838522766431995619643125674091851279160169542181595403978560293 : Int) * 549755813888 * 1262221930387163062009855059237463998668468964510084774592774144 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS02.v.hi + (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-838522766431995619643125674091851279160169542181595403978560293) (2524443860774326124019710118474927997336937929020169549185548288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (4591936632594890623331066523814894021301257324048801 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 4591936632594890623331066523814894021301257324048801 ≤ (4957845606443535972554399420717748073901699550000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (9861108831149711421951992650292687489597413785235037301506048 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (4957845606443535972554399420717748073901699550000000 : Int) * (16136548717 : Int) * (9861108831149711421951992650292687489597413785235037301506048 : Int) = (625019665310472869772390946758504069539435086388062323046875 : Int) * 4591936632594890623331066523814894021301257324048801 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (625019665310472869772390946758504069539435086388062323046875) (9861108831149711421951992650292687489597413785235037301506048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (9861108831149711421951992650292687489597413785235037301506048 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (5048887721548652248039420236949855994673875858040339098371096576 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-23676250415 : Int) * 9861108831149711421951992650292687489597413785235037301506048 + (625019665310472869772390946758504069539435086388062323046875 : Int) * 1099511627776) * (5048887721548652248039420236949855994673875858040339098371096576 : Int) = (211290227035833627675942392273489091649175851672155695243497585 : Int) * 1099511627776 * 9861108831149711421951992650292687489597413785235037301506048 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (211290227035833627675942392273489091649175851672155695243497585) (5048887721548652248039420236949855994673875858040339098371096576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (3034187332661449668292920815474673073722281164687703785078784 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (4957845606443535972554399420717748073901699550000000 : Int) * (64546194869 : Int) * (3034187332661449668292920815474673073722281164687703785078784 : Int) = (192313743175432665222300300909199809510161365567662024609375 : Int) * 4591936632594890623331066523814894021301257324048801 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (192313743175432665222300300909199809510161365567662024609375) (3034187332661449668292920815474673073722281164687703785078784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (3034187332661449668292920815474673073722281164687703785078784 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (388375978580665557541493864380758153436451989080026084490084352 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-23676250411 : Int) * 3034187332661449668292920815474673073722281164687703785078784 + (192313743175432665222300300909199809510161365567662024609375 : Int) * 1099511627776) * (388375978580665557541493864380758153436451989080026084490084352 : Int) = (16253094389166093831751191595335981320396398140866340314591753 : Int) * 1099511627776 * 3034187332661449668292920815474673073722281164687703785078784 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (16253094389166093831751191595335981320396398140866340314591753) (388375978580665557541493864380758153436451989080026084490084352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (24273498661291597346343366523797384589778249317501630280630272 : Nat) := by decide +kernel
  have hInt116 : (-365215303928 : Int) * 24273498661291597346343366523797384589778249317501630280630272 ≤ (-8062718908130938299327618666744126202486706165768020922602949 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-8062718908130938299327618666744126202486706165768020922602949 : Int) * 1099511627776 < ((-365215303928 : Int) + 1) * 24273498661291597346343366523797384589778249317501630280630272 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS02.v.lo + (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-365215303928) 1099511627776 := root129_rdn_cert (-365215303928 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2524443860774326124019710118474927997336937929020169549185548288 : Nat) := by decide +kernel
  have hInt120 : ((-365215303922 : Int) - 1) * 2524443860774326124019710118474927997336937929020169549185548288 < (-838522766431995619643125674091851279160169542181595403978560293 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-838522766431995619643125674091851279160169542181595403978560293 : Int) * 1099511627776 ≤ (-365215303922 : Int) * 2524443860774326124019710118474927997336937929020169549185548288 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS02.v.hi + (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-365215303922) 1099511627776 := root129_rup_cert (-365215303922 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (5048887721548652248039420236949855994673875858040339098371096576 : Nat) := by decide +kernel
  have hInt124 : (46013315065 : Int) * 5048887721548652248039420236949855994673875858040339098371096576 ≤ (211290227035833627675942392273489091649175851672155695243497585 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (211290227035833627675942392273489091649175851672155695243497585 : Int) * 1099511627776 < ((46013315065 : Int) + 1) * 5048887721548652248039420236949855994673875858040339098371096576 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (46013315065) 1099511627776 := root129_rdn_cert (46013315065 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (388375978580665557541493864380758153436451989080026084490084352 : Nat) := by decide +kernel
  have hInt128 : ((46013315071 : Int) - 1) * 388375978580665557541493864380758153436451989080026084490084352 < (16253094389166093831751191595335981320396398140866340314591753 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (16253094389166093831751191595335981320396398140866340314591753 : Int) * 1099511627776 ≤ (46013315071 : Int) * 388375978580665557541493864380758153436451989080026084490084352 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (46013315071) 1099511627776 := root129_rup_cert (46013315071 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-4284243810918881382420359177821328010051257324048801 : Int) * 4591936632594890623331066523814894021301257324048801 = (-4284243810918881382420359177821328010051257324048801 : Int) * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS02.c1 = q11LiteralS005G037082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 = (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS02.c1) - q11LiteralS005G037082FS02.c0) = q11LiteralS005G037082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1652615202147845324184799806905916024633899850000000 : Int) * 4591936632594890623331066523814894021301257324048801 = (1652615202147845324184799806905916024633899850000000 : Int) * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS02.s1 = q11LiteralS005G037082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 = (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS02.s1) - q11LiteralS005G037082FS02.s0) = q11LiteralS005G037082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-365215303928 : Int) * 137438953472 = (-45651912991 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS02.v.lo + (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G037082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-365215303922 : Int) * 549755813888 = (-182607651961 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS02.v.hi + (q11LiteralS005G037082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G037082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (46013315065 : Int) * 1099511627776 = (46013315065 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G037082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (46013315071 : Int) * 1099511627776 = (46013315071 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G037082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G037082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G037082FS04 : FS := ⟨((673117677026873398753739609538162929822056483465617499284967357718401 : Rat) / 763240103438866388093037565870052110185581629946593519284967357718401), ((-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Rat) / 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001), ((-359788894174510638424180615145198497551102376357753166527279800000000 : Rat) / 763240103438866388093037565870052110185581629946593519284967357718401), ((73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Rat) / 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001), ⟨((-350617783803 : Rat) / 1099511627776), ((-87654445949 : Rat) / 274877906944)⟩, ⟨((7401583403 : Rat) / 549755813888), ((14803166815 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G037082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 4 = q11LiteralS005G037082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 3 q11LiteralS005G037082FS03 q11LiteralS005G037082FS04
    q11LiteralS005G037082FS03_exact ?_
  have hBridge1 : q11LiteralS005G037082FS04.c0 = N3.frac (673117677026873398753739609538162929822056483465617499284967357718401) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS04.c1 = N3.frac (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS04.s0 = N3.frac (-359788894174510638424180615145198497551102376357753166527279800000000) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS04.s1 = N3.frac (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS04.v.lo = N3.frac (-350617783803) (1099511627776) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS04.v.hi = N3.frac (-87654445949) (274877906944) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS04.d.lo = N3.frac (7401583403) (549755813888) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS04.d.hi = N3.frac (14803166815) (1099511627776) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS03.c0 = N3.frac (-4284243810918881382420359177821328010051257324048801) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS03.c1 = N3.frac (673117677026873398753739609538162929822056483465617499284967357718401) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS03.s0 = N3.frac (1652615202147845324184799806905916024633899850000000) (4591936632594890623331066523814894021301257324048801) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS03.s1 = N3.frac (-359788894174510638424180615145198497551102376357753166527279800000000) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS03.v.lo = N3.frac (-45651912991) (137438953472) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS03.v.hi = N3.frac (-182607651961) (549755813888) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS03.d.lo = N3.frac (46013315065) (1099511627776) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS03.d.hi = N3.frac (46013315071) (1099511627776) := by simp only [q11LiteralS005G037082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) = (-222079181002722645520192436589956216565358800637638467273277636401058802292597495096002 : Int) * 166213117581189601 * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS03.c1) = N3.frac (-222079181002722645520192436589956216565358800637638467273277636401058802292597495096002) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-222079181002722645520192436589956216565358800637638467273277636401058802292597495096002 : Int) * 4591936632594890623331066523814894021301257324048801 - (-4284243810918881382420359177821328010051257324048801 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) * (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) = (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS03.c1) - q11LiteralS005G037082FS03.c0) = N3.frac (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) = (118703795308231961427255729522668304415838373295213473384949074899225805154719600000000 : Int) * 166213117581189601 * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS03.s1) = N3.frac (118703795308231961427255729522668304415838373295213473384949074899225805154719600000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4591936632594890623331066523814894021301257324048801 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((118703795308231961427255729522668304415838373295213473384949074899225805154719600000000 : Int) * 4591936632594890623331066523814894021301257324048801 - (1652615202147845324184799806905916024633899850000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) * (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) = (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 * 4591936632594890623331066523814894021301257324048801 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS03.s1) - q11LiteralS005G037082FS03.s0) = N3.frac (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * (763240103438866388093037565870052110185581629946593519284967357718401 : Int) = (-1439155576698042553696722460580793990204409505431012666109119200000000 : Int) * 1 * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) = N3.frac (-1439155576698042553696722460580793990204409505431012666109119200000000) (763240103438866388093037565870052110185581629946593519284967357718401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (763240103438866388093037565870052110185581629946593519284967357718401 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 ≤ (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G037082FS03.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (209797842128997649419087369645524454340023141846975577083806726772996190234476544 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * (4137988479 : Int) * (209797842128997649419087369645524454340023141846975577083806726772996190234476544 : Int) = (2785353192548445097434547462434876714428555248667979204661985664129815064302079 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (2785353192548445097434547462434876714428555248667979204661985664129815064302079) (209797842128997649419087369645524454340023141846975577083806726772996190234476544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (209797842128997649419087369645524454340023141846975577083806726772996190234476544 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (209797842128997649419087369645524454340023141846975577083806726772996190234476544 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-45651912991 : Int) * 209797842128997649419087369645524454340023141846975577083806726772996190234476544 + (2785353192548445097434547462434876714428555248667979204661985664129815064302079 : Int) * 137438953472) * (209797842128997649419087369645524454340023141846975577083806726772996190234476544 : Int) = (-66901388394317491376361031277553223579227679617431715433821635033541414398992703 : Int) * 137438953472 * 209797842128997649419087369645524454340023141846975577083806726772996190234476544 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS03.v.lo + (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-66901388394317491376361031277553223579227679617431715433821635033541414398992703) (209797842128997649419087369645524454340023141846975577083806726772996190234476544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * (16551953917 : Int) * (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) = (11141412770866898066765063248493246467252383924493973302113560155804227614926717 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (11141412770866898066765063248493246467252383924493973302113560155804227614926717) (839191368515990597676349478582097817360092567387902308335226907091984760937906176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-182607651961 : Int) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 + (11141412770866898066765063248493246467252383924493973302113560155804227614926717 : Int) * 549755813888) * (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) = (-267605553572017407207784053382900929312152242878791315472141361519170886091942005 : Int) * 549755813888 * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS03.v.hi + (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-267605553572017407207784053382900929312152242878791315472141361519170886091942005) (839191368515990597676349478582097817360092567387902308335226907091984760937906176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (763240103438866388093037565870052110185581629946593519284967357718401 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-1439155576698042553696722460580793990204409505431012666109119200000000 : Int) * 1 < (0 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (409761410408198534021655018838914949882857698919874173991810013228508184051712 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-1439155576698042553696722460580793990204409505431012666109119200000000 : Int) * (16551953917 : Int) * (409761410408198534021655018838914949882857698919874173991810013228508184051712 : Int) = (-11631267961376737975045482500718823818913054464888126402383519869072219921875 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-11631267961376737975045482500718823818913054464888126402383519869072219921875) (409761410408198534021655018838914949882857698919874173991810013228508184051712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (409761410408198534021655018838914949882857698919874173991810013228508184051712 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((46013315065 : Int) * 409761410408198534021655018838914949882857698919874173991810013228508184051712 + (-11631267961376737975045482500718823818913054464888126402383519869072219921875 : Int) * 1099511627776) * (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) = (11298370564876189708870353889787247412803327614917963854264907857077438361011065 : Int) * 1099511627776 * 409761410408198534021655018838914949882857698919874173991810013228508184051712 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (11298370564876189708870353889787247412803327614917963854264907857077438361011065) (839191368515990597676349478582097817360092567387902308335226907091984760937906176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (102440352602049633505413754709728737470714424729968543497952503307127046012928 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-1439155576698042553696722460580793990204409505431012666109119200000000 : Int) * (4137988479 : Int) * (102440352602049633505413754709728737470714424729968543497952503307127046012928 : Int) = (-2907816990168506322777722852511649013739397162339657393389945803924656640625 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-2907816990168506322777722852511649013739397162339657393389945803924656640625) (102440352602049633505413754709728737470714424729968543497952503307127046012928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (102440352602049633505413754709728737470714424729968543497952503307127046012928 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((46013315071 : Int) * 102440352602049633505413754709728737470714424729968543497952503307127046012928 + (-2907816990168506322777722852511649013739397162339657393389945803924656640625 : Int) * 1099511627776) * (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Int) = (11298370570894785906201594772042195268604434266235863139375481638896361707321471 : Int) * 1099511627776 * 102440352602049633505413754709728737470714424729968543497952503307127046012928 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (11298370570894785906201594772042195268604434266235863139375481638896361707321471) (839191368515990597676349478582097817360092567387902308335226907091984760937906176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (209797842128997649419087369645524454340023141846975577083806726772996190234476544 : Nat) := by decide +kernel
  have hInt116 : (-350617783803 : Int) * 209797842128997649419087369645524454340023141846975577083806726772996190234476544 ≤ (-66901388394317491376361031277553223579227679617431715433821635033541414398992703 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-66901388394317491376361031277553223579227679617431715433821635033541414398992703 : Int) * 1099511627776 < ((-350617783803 : Int) + 1) * 209797842128997649419087369645524454340023141846975577083806726772996190234476544 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS03.v.lo + (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-350617783803) 1099511627776 := root129_rdn_cert (-350617783803 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Nat) := by decide +kernel
  have hInt120 : ((-350617783796 : Int) - 1) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 < (-267605553572017407207784053382900929312152242878791315472141361519170886091942005 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-267605553572017407207784053382900929312152242878791315472141361519170886091942005 : Int) * 1099511627776 ≤ (-350617783796 : Int) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS03.v.hi + (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-350617783796) 1099511627776 := root129_rup_cert (-350617783796 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Nat) := by decide +kernel
  have hInt124 : (14803166806 : Int) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 ≤ (11298370564876189708870353889787247412803327614917963854264907857077438361011065 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (11298370564876189708870353889787247412803327614917963854264907857077438361011065 : Int) * 1099511627776 < ((14803166806 : Int) + 1) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (14803166806) 1099511627776 := root129_rdn_cert (14803166806 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (839191368515990597676349478582097817360092567387902308335226907091984760937906176 : Nat) := by decide +kernel
  have hInt128 : ((14803166815 : Int) - 1) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 < (11298370570894785906201594772042195268604434266235863139375481638896361707321471 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (11298370570894785906201594772042195268604434266235863139375481638896361707321471 : Int) * 1099511627776 ≤ (14803166815 : Int) * 839191368515990597676349478582097817360092567387902308335226907091984760937906176 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (14803166815) 1099511627776 := root129_rup_cert (14803166815 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 = (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS03.c1 = q11LiteralS005G037082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 = (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS03.c1) - q11LiteralS005G037082FS03.c0) = q11LiteralS005G037082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 = (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS03.s1 = q11LiteralS005G037082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 = (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS03.s1) - q11LiteralS005G037082FS03.s0) = q11LiteralS005G037082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-350617783803 : Int) * 1099511627776 = (-350617783803 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS03.v.lo + (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G037082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-350617783796 : Int) * 274877906944 = (-87654445949 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS03.v.hi + (q11LiteralS005G037082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G037082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (14803166806 : Int) * 549755813888 = (7401583403 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G037082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (14803166815 : Int) * 1099511627776 = (14803166815 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G037082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G037082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G037082FS05 : FS := ⟨((-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Rat) / 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001), ((15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Rat) / 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601), ((73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Rat) / 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001), ((-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Rat) / 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601), ⟨((-173759365013 : Rat) / 549755813888), ((-347518730017 : Rat) / 1099511627776)⟩, ⟨((3890167185 : Rat) / 1099511627776), ((1945083599 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G037082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 5 = q11LiteralS005G037082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 4 q11LiteralS005G037082FS04 q11LiteralS005G037082FS05
    q11LiteralS005G037082FS04_exact ?_
  have hBridge1 : q11LiteralS005G037082FS05.c0 = N3.frac (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS05.c1 = N3.frac (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS05.s0 = N3.frac (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS05.s1 = N3.frac (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS05.v.lo = N3.frac (-173759365013) (549755813888) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS05.v.hi = N3.frac (-347518730017) (1099511627776) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS05.d.lo = N3.frac (3890167185) (1099511627776) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS05.d.hi = N3.frac (1945083599) (549755813888) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS04.c0 = N3.frac (673117677026873398753739609538162929822056483465617499284967357718401) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS04.c1 = N3.frac (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS04.s0 = N3.frac (-359788894174510638424180615145198497551102376357753166527279800000000) (763240103438866388093037565870052110185581629946593519284967357718401) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS04.s1 = N3.frac (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS04.v.lo = N3.frac (-350617783803) (1099511627776) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS04.v.hi = N3.frac (-87654445949) (274877906944) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS04.d.lo = N3.frac (7401583403) (549755813888) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS04.d.hi = N3.frac (14803166815) (1099511627776) := by simp only [q11LiteralS005G037082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) = (34219695771693545826778866955254009303812695649407349424697435788507441303202095148441307586678859075202 : Int) * 166213117581189601 * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS04.c1) = N3.frac (34219695771693545826778866955254009303812695649407349424697435788507441303202095148441307586678859075202) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((34219695771693545826778866955254009303812695649407349424697435788507441303202095148441307586678859075202 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 - (673117677026873398753739609538162929822056483465617499284967357718401 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) * (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) = (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS04.c1) - q11LiteralS005G037082FS04.c0) = N3.frac (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) = (-24100228888929828151946417864405574361142360848569236015173588566802946797838217979710534488599500000000 : Int) * 166213117581189601 * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS04.s1) = N3.frac (-24100228888929828151946417864405574361142360848569236015173588566802946797838217979710534488599500000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (763240103438866388093037565870052110185581629946593519284967357718401 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-24100228888929828151946417864405574361142360848569236015173588566802946797838217979710534488599500000000 : Int) * 763240103438866388093037565870052110185581629946593519284967357718401 - (-359788894174510638424180615145198497551102376357753166527279800000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) * (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) = (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 * 763240103438866388093037565870052110185581629946593519284967357718401 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS04.s1) - q11LiteralS005G037082FS04.s0) = N3.frac (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) = (365236624439224450102057284458045573117661775518905336100977112185080641108498750000000 : Int) * 1 * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) = N3.frac (365236624439224450102057284458045573117661775518905336100977112185080641108498750000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 1 < (0 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge70 : q11LiteralS005G037082FS04.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (5364792831087221469728136215374011508307891278790725512428219228398372815740150864388179546341376 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * (-1895249109 : Int) * (5364792831087221469728136215374011508307891278790725512428219228398372815740150864388179546341376 : Int) = (15121060175917053852351440184899003992317461364834673932275887244232114859175322302935756152393 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (15121060175917053852351440184899003992317461364834673932275887244232114859175322302935756152393) (5364792831087221469728136215374011508307891278790725512428219228398372815740150864388179546341376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (5364792831087221469728136215374011508307891278790725512428219228398372815740150864388179546341376 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-350617783803 : Int) * 5364792831087221469728136215374011508307891278790725512428219228398372815740150864388179546341376 + (15121060175917053852351440184899003992317461364834673932275887244232114859175322302935756152393 : Int) * 1099511627776) * (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 : Int) = (-3391261982888504109567952380867106711795670104406014496012486967466698607295594621177566255605045 : Int) * 1099511627776 * 5364792831087221469728136215374011508307891278790725512428219228398372815740150864388179546341376 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS04.v.lo + (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-3391261982888504109567952380867106711795670104406014496012486967466698607295594621177566255605045) (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * (-3790498219 : Int) * (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 : Int) = (393147564677562632294501133454051484933736988142856755199554721862574130961903771022628407510219 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (393147564677562632294501133454051484933736988142856755199554721862574130961903771022628407510219) (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-87654445949 : Int) * 139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 + (393147564677562632294501133454051484933736988142856755199554721862574130961903771022628407510219 : Int) * 274877906944) * (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 : Int) = (-44086405776558810572861071975151547265544023540814234790626638392716932128355066727387971342481577 : Int) * 274877906944 * 139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS04.v.hi + (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-44086405776558810572861071975151547265544023540814234790626638392716932128355066727387971342481577) (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 ≤ (365236624439224450102057284458045573117661775518905336100977112185080641108498750000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1089723543814591861038527668747846087625040416004366119711982030768419478197218144328848970350592 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (365236624439224450102057284458045573117661775518905336100977112185080641108498750000000 : Int) * (-3790498219 : Int) * (1089723543814591861038527668747846087625040416004366119711982030768419478197218144328848970350592 : Int) = (-10815849800394157436352363320110922852526025293349909979065235530447745066352677325302548828125 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-10815849800394157436352363320110922852526025293349909979065235530447745066352677325302548828125) (1089723543814591861038527668747846087625040416004366119711982030768419478197218144328848970350592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1089723543814591861038527668747846087625040416004366119711982030768419478197218144328848970350592 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (69742306804133879106465770799862149608002586624279431661566849969178846604621961237046334102437888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((7401583403 : Int) * 1089723543814591861038527668747846087625040416004366119711982030768419478197218144328848970350592 + (-10815849800394157436352363320110922852526025293349909979065235530447745066352677325302548828125 : Int) * 549755813888) * (69742306804133879106465770799862149608002586624279431661566849969178846604621961237046334102437888 : Int) = (246754310309231987136852424773443620993611309497486582571078992760979273863997949661608022427403 : Int) * 549755813888 * 1089723543814591861038527668747846087625040416004366119711982030768419478197218144328848970350592 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (246754310309231987136852424773443620993611309497486582571078992760979273863997949661608022427403) (69742306804133879106465770799862149608002586624279431661566849969178846604621961237046334102437888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (41912443992868917732251064182609464908655400615552543065845462721862287622969928628032652705792 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (365236624439224450102057284458045573117661775518905336100977112185080641108498750000000 : Int) * (-1895249109 : Int) * (41912443992868917732251064182609464908655400615552543065845462721862287622969928628032652705792 : Int) = (-415994222982336396458497011680330781449905548206468359916299522775340822207951339101630859375 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-415994222982336396458497011680330781449905548206468359916299522775340822207951339101630859375) (41912443992868917732251064182609464908655400615552543065845462721862287622969928628032652705792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (41912443992868917732251064182609464908655400615552543065845462721862287622969928628032652705792 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((14803166815 : Int) * 41912443992868917732251064182609464908655400615552543065845462721862287622969928628032652705792 + (-415994222982336396458497011680330781449905548206468359916299522775340822207951339101630859375 : Int) * 1099511627776) * (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 : Int) = (37962201701957327093307831701209616979260667681864070393464154163725771606268103230646424829755 : Int) * 1099511627776 * 41912443992868917732251064182609464908655400615552543065845462721862287622969928628032652705792 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (37962201701957327093307831701209616979260667681864070393464154163725771606268103230646424829755) (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 : Nat) := by decide +kernel
  have hInt116 : (-347518730026 : Int) * 10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 ≤ (-3391261982888504109567952380867106711795670104406014496012486967466698607295594621177566255605045 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-3391261982888504109567952380867106711795670104406014496012486967466698607295594621177566255605045 : Int) * 1099511627776 < ((-347518730026 : Int) + 1) * 10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS04.v.lo + (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-347518730026) 1099511627776 := root129_rdn_cert (-347518730026 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 : Nat) := by decide +kernel
  have hInt120 : ((-347518730017 : Int) - 1) * 139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 < (-44086405776558810572861071975151547265544023540814234790626638392716932128355066727387971342481577 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-44086405776558810572861071975151547265544023540814234790626638392716932128355066727387971342481577 : Int) * 1099511627776 ≤ (-347518730017 : Int) * 139484613608267758212931541599724299216005173248558863323133699938357693209243922474092668204875776 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS04.v.hi + (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-347518730017) 1099511627776 := root129_rup_cert (-347518730017 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (69742306804133879106465770799862149608002586624279431661566849969178846604621961237046334102437888 : Nat) := by decide +kernel
  have hInt124 : (3890167185 : Int) * 69742306804133879106465770799862149608002586624279431661566849969178846604621961237046334102437888 ≤ (246754310309231987136852424773443620993611309497486582571078992760979273863997949661608022427403 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (246754310309231987136852424773443620993611309497486582571078992760979273863997949661608022427403 : Int) * 1099511627776 < ((3890167185 : Int) + 1) * 69742306804133879106465770799862149608002586624279431661566849969178846604621961237046334102437888 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (3890167185) 1099511627776 := root129_rdn_cert (3890167185 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 : Nat) := by decide +kernel
  have hInt128 : ((3890167198 : Int) - 1) * 10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 < (37962201701957327093307831701209616979260667681864070393464154163725771606268103230646424829755 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (37962201701957327093307831701209616979260667681864070393464154163725771606268103230646424829755 : Int) * 1099511627776 ≤ (3890167198 : Int) * 10729585662174442939456272430748023016615782557581451024856438456796745631480301728776359092682752 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (3890167198) 1099511627776 := root129_rup_cert (3890167198 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 = (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS04.c1 = q11LiteralS005G037082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 = (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS04.c1) - q11LiteralS005G037082FS04.c0) = q11LiteralS005G037082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 = (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS04.s1 = q11LiteralS005G037082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 = (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS04.s1) - q11LiteralS005G037082FS04.s0) = q11LiteralS005G037082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-347518730026 : Int) * 549755813888 = (-173759365013 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS04.v.lo + (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G037082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-347518730017 : Int) * 1099511627776 = (-347518730017 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS04.v.hi + (q11LiteralS005G037082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G037082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (3890167185 : Int) * 1099511627776 = (3890167185 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G037082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (3890167198 : Int) * 549755813888 = (1945083599 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G037082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G037082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G037082FS06 : FS := ⟨((15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Rat) / 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601), ((-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Rat) / 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201), ((-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Rat) / 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601), ((2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Rat) / 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201), ⟨((-176954498301 : Rat) / 549755813888), ((-353908996591 : Rat) / 1099511627776)⟩, ⟨((19320483649 : Rat) / 549755813888), ((9660241829 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G037082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 6 = q11LiteralS005G037082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 5 q11LiteralS005G037082FS05 q11LiteralS005G037082FS06
    q11LiteralS005G037082FS05_exact ?_
  have hBridge1 : q11LiteralS005G037082FS06.c0 = N3.frac (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS06.c1 = N3.frac (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS06.s0 = N3.frac (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS06.s1 = N3.frac (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS06.v.lo = N3.frac (-176954498301) (549755813888) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS06.v.hi = N3.frac (-353908996591) (1099511627776) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS06.d.lo = N3.frac (19320483649) (549755813888) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS06.d.hi = N3.frac (9660241829) (274877906944) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS05.c0 = N3.frac (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS05.c1 = N3.frac (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS05.s0 = N3.frac (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000) (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS05.s1 = N3.frac (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS05.v.lo = N3.frac (-173759365013) (549755813888) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS05.v.hi = N3.frac (-347518730017) (1099511627776) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS05.d.lo = N3.frac (3890167185) (1099511627776) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS05.d.hi = N3.frac (1945083599) (549755813888) := by simp only [q11LiteralS005G037082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) = (-5154638175349753059371413039667306034279247126650071665482115110832501850741683412096447132282445860829193345685879374402 : Int) * 166213117581189601 * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS05.c1) = N3.frac (-5154638175349753059371413039667306034279247126650071665482115110832501850741683412096447132282445860829193345685879374402) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-5154638175349753059371413039667306034279247126650071665482115110832501850741683412096447132282445860829193345685879374402 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 - (-103719232133363688646677381133482992657155232960381653512539144623345391146298747548001 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) * (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) = (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS05.c1) - q11LiteralS005G037082FS05.c0) = N3.frac (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) = (4671891717518906393314111346763195962357567023239980763985047145240350336699244389993134778630841343480858944559400000000 : Int) * 166213117581189601 * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS05.s1) = N3.frac (4671891717518906393314111346763195962357567023239980763985047145240350336699244389993134778630841343480858944559400000000) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4671891717518906393314111346763195962357567023239980763985047145240350336699244389993134778630841343480858944559400000000 : Int) * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 - (73047324887844890020411456891609114623532355103781067220195422437016128221699750000000 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) * (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) = (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 * 126860517055563612496308943809457831972399774939330075833944374552045422396298747548001 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS05.s1) - q11LiteralS005G037082FS05.s0) = N3.frac (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) = (-84962477419588348518416223795179146788465612129596107086982477826752221394896790726957924158958200000000 : Int) * 1 * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) = N3.frac (-84962477419588348518416223795179146788465612129596107086982477826752221394896790726957924158958200000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 ≤ (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G037082FS05.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * (-4312205189 : Int) * (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) = (-67372203596421643691116457682802324062133982250908494039975826506777170306445821751819029183895959190342902811589 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-67372203596421643691116457682802324062133982250908494039975826506777170306445821751819029183895959190342902811589) (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5796043120609451997950502483460874453997885826280660971295207518570687296516499469821544735893011999442732627001344 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-173759365013 : Int) * 11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 + (-67372203596421643691116457682802324062133982250908494039975826506777170306445821751819029183895959190342902811589 : Int) * 549755813888) * (5796043120609451997950502483460874453997885826280660971295207518570687296516499469821544735893011999442732627001344 : Int) = (-1865620838608910641479629199720586859000984836286490191156857203989503275083791685226273133416328943459774435082701 : Int) * 549755813888 * 11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS05.v.lo + (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-1865620838608910641479629199720586859000984836286490191156857203989503275083791685226273133416328943459774435082701) (5796043120609451997950502483460874453997885826280660971295207518570687296516499469821544735893011999442732627001344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * (-8624410377 : Int) * (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 : Int) = (-134744407177219679357206339179849666954515857869830375939425217122756142673341515499178245137921277087346376085577 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-134744407177219679357206339179849666954515857869830375939425217122756142673341515499178245137921277087346376085577) (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-347518730017 : Int) * 23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 + (-134744407177219679357206339179849666954515857869830375939425217122756142673341515499178245137921277087346376085577 : Int) * 1099511627776) * (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) = (-3731241677115123009776794045530938556466310497148034387454372463008023534237174608871559204304834477952851722477397 : Int) * 1099511627776 * 23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS05.v.hi + (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-3731241677115123009776794045530938556466310497148034387454372463008023534237174608871559204304834477952851722477397) (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-84962477419588348518416223795179146788465612129596107086982477826752221394896790726957924158958200000000 : Int) * 1 < (0 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge94 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (45281586879761343733988300652038081671858483017817663838243808738833494504035152107980818249164156245646348648448 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-84962477419588348518416223795179146788465612129596107086982477826752221394896790726957924158958200000000 : Int) * (-8624410377 : Int) * (45281586879761343733988300652038081671858483017817663838243808738833494504035152107980818249164156245646348648448 : Int) = (1431154827955324093809612218953705773704002049137003388241747897238699739074119720292135341325972846853987109375 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (1431154827955324093809612218953705773704002049137003388241747897238699739074119720292135341325972846853987109375) (45281586879761343733988300652038081671858483017817663838243808738833494504035152107980818249164156245646348648448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (45281586879761343733988300652038081671858483017817663838243808738833494504035152107980818249164156245646348648448 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((3890167185 : Int) * 45281586879761343733988300652038081671858483017817663838243808738833494504035152107980818249164156245646348648448 + (1431154827955324093809612218953705773704002049137003388241747897238699739074119720292135341325972846853987109375 : Int) * 1099511627776) * (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 : Int) = (814778878283227674763512570535578300954248103523654945947885858769330299100637083682072396927776430443036533823185 : Int) * 1099511627776 * 45281586879761343733988300652038081671858483017817663838243808738833494504035152107980818249164156245646348648448 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (814778878283227674763512570535578300954248103523654945947885858769330299100637083682072396927776430443036533823185) (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (22640793439880671866994150326019040835929241508908831919121904369416747252017576053990409124582078122823174324224 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-84962477419588348518416223795179146788465612129596107086982477826752221394896790726957924158958200000000 : Int) * (-4312205189 : Int) * (22640793439880671866994150326019040835929241508908831919121904369416747252017576053990409124582078122823174324224 : Int) = (715577414060633216259872856076868730401980660104112643466182646946481195539747576352021567857281271238476171875 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 * 549755813888 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (715577414060633216259872856076868730401980660104112643466182646946481195539747576352021567857281271238476171875) (22640793439880671866994150326019040835929241508908831919121904369416747252017576053990409124582078122823174324224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (22640793439880671866994150326019040835929241508908831919121904369416747252017576053990409124582078122823174324224 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((1945083599 : Int) * 22640793439880671866994150326019040835929241508908831919121904369416747252017576053990409124582078122823174324224 + (715577414060633216259872856076868730401980660104112643466182646946481195539747576352021567857281271238476171875 : Int) * 549755813888) * (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Int) = (407389439321153309337035332374291675970289245980103051734076921965110935184609993485578263479316638207703658905999 : Int) * 549755813888 * 22640793439880671866994150326019040835929241508908831919121904369416747252017576053990409124582078122823174324224 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (407389439321153309337035332374291675970289245980103051734076921965110935184609993485578263479316638207703658905999) (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (5796043120609451997950502483460874453997885826280660971295207518570687296516499469821544735893011999442732627001344 : Nat) := by decide +kernel
  have hInt116 : (-353908996602 : Int) * 5796043120609451997950502483460874453997885826280660971295207518570687296516499469821544735893011999442732627001344 ≤ (-1865620838608910641479629199720586859000984836286490191156857203989503275083791685226273133416328943459774435082701 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1865620838608910641479629199720586859000984836286490191156857203989503275083791685226273133416328943459774435082701 : Int) * 1099511627776 < ((-353908996602 : Int) + 1) * 5796043120609451997950502483460874453997885826280660971295207518570687296516499469821544735893011999442732627001344 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS05.v.lo + (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-353908996602) 1099511627776 := root129_rdn_cert (-353908996602 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Nat) := by decide +kernel
  have hInt120 : ((-353908996591 : Int) - 1) * 11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 < (-3731241677115123009776794045530938556466310497148034387454372463008023534237174608871559204304834477952851722477397 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-3731241677115123009776794045530938556466310497148034387454372463008023534237174608871559204304834477952851722477397 : Int) * 1099511627776 ≤ (-353908996591 : Int) * 11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS05.v.hi + (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-353908996591) 1099511627776 := root129_rup_cert (-353908996591 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 : Nat) := by decide +kernel
  have hInt124 : (38640967298 : Int) * 23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 ≤ (814778878283227674763512570535578300954248103523654945947885858769330299100637083682072396927776430443036533823185 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (814778878283227674763512570535578300954248103523654945947885858769330299100637083682072396927776430443036533823185 : Int) * 1099511627776 < ((38640967298 : Int) + 1) * 23184172482437807991802009933843497815991543305122643885180830074282749186065997879286178943572047997770930508005376 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (38640967298) 1099511627776 := root129_rdn_cert (38640967298 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 : Nat) := by decide +kernel
  have hInt128 : ((38640967316 : Int) - 1) * 11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 < (407389439321153309337035332374291675970289245980103051734076921965110935184609993485578263479316638207703658905999 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (407389439321153309337035332374291675970289245980103051734076921965110935184609993485578263479316638207703658905999 : Int) * 1099511627776 ≤ (38640967316 : Int) * 11592086241218903995901004966921748907995771652561321942590415037141374593032998939643089471786023998885465254002688 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (38640967316) 1099511627776 := root129_rup_cert (38640967316 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 = (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS05.c1 = q11LiteralS005G037082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 = (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS05.c1) - q11LiteralS005G037082FS05.c0) = q11LiteralS005G037082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 = (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS05.s1 = q11LiteralS005G037082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 = (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS05.s1) - q11LiteralS005G037082FS05.s0) = q11LiteralS005G037082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-353908996602 : Int) * 549755813888 = (-176954498301 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS05.v.lo + (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G037082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-353908996591 : Int) * 1099511627776 = (-353908996591 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS05.v.hi + (q11LiteralS005G037082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G037082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (38640967298 : Int) * 549755813888 = (19320483649 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G037082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (38640967316 : Int) * 274877906944 = (9660241829 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G037082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G037082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G037082FS07 : FS := ⟨((-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Rat) / 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201), ((323639358754737033274952325949131704516647099122398273169759933956456214485727768924801249242055434711122646849815247275165117988413996801 : Rat) / 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801), ((2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Rat) / 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201), ((-484360529333628367936380085495674401297489431665646237558135111805142301930018301511947703578302554138007280701332451183705871199600000000 : Rat) / 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801), ⟨((-21875170351 : Rat) / 68719476736), ((-350002725603 : Rat) / 1099511627776)⟩, ⟨((6941791709 : Rat) / 1099511627776), ((6941791733 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G037082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 7 = q11LiteralS005G037082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S 6 q11LiteralS005G037082FS06 q11LiteralS005G037082FS07
    q11LiteralS005G037082FS06_exact ?_
  have hBridge1 : q11LiteralS005G037082FS07.c0 = N3.frac (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G037082FS07.c1 = N3.frac (323639358754737033274952325949131704516647099122398273169759933956456214485727768924801249242055434711122646849815247275165117988413996801) (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G037082FS07.s0 = N3.frac (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G037082FS07.s1 = N3.frac (-484360529333628367936380085495674401297489431665646237558135111805142301930018301511947703578302554138007280701332451183705871199600000000) (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G037082FS07.v.lo = N3.frac (-21875170351) (68719476736) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G037082FS07.v.hi = N3.frac (-350002725603) (1099511627776) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G037082FS07.d.lo = N3.frac (6941791709) (1099511627776) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G037082FS07.d.hi = N3.frac (6941791733) (1099511627776) := by simp only [q11LiteralS005G037082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082C = N3.frac (-164963117581189601) (166213117581189601) := by simp only [q11LiteralS005G037082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082S = N3.frac (20346259950000000) (166213117581189601) := by simp only [q11LiteralS005G037082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G037082FS06.c0 = N3.frac (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G037082FS06.c1 = N3.frac (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G037082FS06.s0 = N3.frac (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000) (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G037082FS06.s1 = N3.frac (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G037082FS06.v.lo = N3.frac (-176954498301) (549755813888) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G037082FS06.v.hi = N3.frac (-353908996591) (1099511627776) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G037082FS06.d.lo = N3.frac (19320483649) (549755813888) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G037082FS06.d.hi = N3.frac (9660241829) (274877906944) := by simp only [q11LiteralS005G037082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-329926235162379202 : Int) * (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) = (755269660065818295766999520278075725595134747728749210472423267188620350927876534623566460990267472853292074124133383602365235976827993602 : Int) * 166213117581189601 * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS06.c1) = N3.frac (755269660065818295766999520278075725595134747728749210472423267188620350927876534623566460990267472853292074124133383602365235976827993602) (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((755269660065818295766999520278075725595134747728749210472423267188620350927876534623566460990267472853292074124133383602365235976827993602 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 - (15623608025026576185754981169752106631986612140526435890798197939550128004459813229870641293339429537601 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) * (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) = (323639358754737033274952325949131704516647099122398273169759933956456214485727768924801249242055434711122646849815247275165117988413996801 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS06.c1) - q11LiteralS005G037082FS06.c0) = N3.frac (323639358754737033274952325949131704516647099122398273169759933956456214485727768924801249242055434711122646849815247275165117988413996801) (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-164963117581189601 : Int) * (166213117581189601 : Int) = (-329926235162379202 : Int) * 1 * 166213117581189601 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G037082C) = N3.frac (-329926235162379202) (166213117581189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-329926235162379202 : Int) * (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) = (-875567430987516946206620237837592778216842600466596994206645422059765769586381498407597913530497655390984418403928289571485274599300000000 : Int) * 166213117581189601 * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS06.s1) = N3.frac (-875567430987516946206620237837592778216842600466596994206645422059765769586381498407597913530497655390984418403928289571485274599300000000) (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-875567430987516946206620237837592778216842600466596994206645422059765769586381498407597913530497655390984418403928289571485274599300000000 : Int) * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 - (-14160412903264724753069370632529857798077602021599351181163746304458703565816131787826320693159700000000 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) * (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) = (-484360529333628367936380085495674401297489431665646237558135111805142301930018301511947703578302554138007280701332451183705871199600000000 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 * 21085882037766903514968371322396249357545041953128606005685314880140821684168256869530686293339429537601 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS06.s1) - q11LiteralS005G037082FS06.s0) = N3.frac (-484360529333628367936380085495674401297489431665646237558135111805142301930018301511947703578302554138007280701332451183705871199600000000) (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) = (18576794942954850149736342050881105938413114750056770235315994646228715211488954200099751933600362360880174023617550000000 : Int) * 1 * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) = N3.frac (18576794942954850149736342050881105938413114750056770235315994646228715211488954200099751933600362360880174023617550000000) (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * 1 < (0 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge70 : q11LiteralS005G037082FS06.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * (-2990227647 : Int) * (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 : Int) = (6845251992032628601741042040679647513997014364088861630117941897062262920692081729898720089280899672412940099666467341421962246047 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (6845251992032628601741042040679647513997014364088861630117941897062262920692081729898720089280899672412940099666467341421962246047) (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-176954498301 : Int) * 1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 + (6845251992032628601741042040679647513997014364088861630117941897062262920692081729898720089280899672412940099666467341421962246047 : Int) * 549755813888) * (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 : Int) = (-306668029814376047012894880484375523397010787266825968225645368529376918042558285472053435430221720432115673219190088813616431849727 : Int) * 549755813888 * 1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 := by decide +kernel
  have hBridge80 : (q11LiteralS005G037082FS06.v.lo + (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-306668029814376047012894880484375523397010787266825968225645368529376918042558285472053435430221720432115673219190088813616431849727) (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (3853513586846015779548131652039112986627185750505413180315346530987213725266433835864317604360057716812355502303302989063363783294976 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * (-5980455295 : Int) * (3853513586846015779548131652039112986627185750505413180315346530987213725266433835864317604360057716812355502303302989063363783294976 : Int) = (13690503986354464849227802317553852572555333332421125322556813712982286270974045758378194933351450344692011686683516355686864179295 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (13690503986354464849227802317553852572555333332421125322556813712982286270974045758378194933351450344692011686683516355686864179295) (3853513586846015779548131652039112986627185750505413180315346530987213725266433835864317604360057716812355502303302989063363783294976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (3853513586846015779548131652039112986627185750505413180315346530987213725266433835864317604360057716812355502303302989063363783294976 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (240844599177875986221758228252444561664199109406588323769709158186700857829152114741519850272503607300772218893956436816460236455936 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-353908996591 : Int) * 3853513586846015779548131652039112986627185750505413180315346530987213725266433835864317604360057716812355502303302989063363783294976 + (13690503986354464849227802317553852572555333332421125322556813712982286270974045758378194933351450344692011686683516355686864179295 : Int) * 1099511627776) * (240844599177875986221758228252444561664199109406588323769709158186700857829152114741519850272503607300772218893956436816460236455936 : Int) = (-76667007451041420519432682398196496619807150561165566826999583352308965579519170484604109963073089161089479648599668839396903197031 : Int) * 1099511627776 * 3853513586846015779548131652039112986627185750505413180315346530987213725266433835864317604360057716812355502303302989063363783294976 := by decide +kernel
  have hBridge90 : (q11LiteralS005G037082FS06.v.hi + (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-76667007451041420519432682398196496619807150561165566826999583352308965579519170484604109963073089161089479648599668839396903197031) (240844599177875986221758228252444561664199109406588323769709158186700857829152114741519850272503607300772218893956436816460236455936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 ≤ (18576794942954850149736342050881105938413114750056770235315994646228715211488954200099751933600362360880174023617550000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (30105574897234498277719778531555570208024888675823540471213644773337607228644014342689981284062950912596527361744554602057529556992 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (18576794942954850149736342050881105938413114750056770235315994646228715211488954200099751933600362360880174023617550000000 : Int) * (-5980455295 : Int) * (30105574897234498277719778531555570208024888675823540471213644773337607228644014342689981284062950912596527361744554602057529556992 : Int) = (-867950716255652785343142575563461479881552000034528227378077626408048216153095007656242585777240433555035450000508062128337890625 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-867950716255652785343142575563461479881552000034528227378077626408048216153095007656242585777240433555035450000508062128337890625) (30105574897234498277719778531555570208024888675823540471213644773337607228644014342689981284062950912596527361744554602057529556992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (30105574897234498277719778531555570208024888675823540471213644773337607228644014342689981284062950912596527361744554602057529556992 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((19320483649 : Int) * 30105574897234498277719778531555570208024888675823540471213644773337607228644014342689981284062950912596527361744554602057529556992 + (-867950716255652785343142575563461479881552000034528227378077626408048216153095007656242585777240433555035450000508062128337890625 : Int) * 549755813888) * (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 : Int) = (12164622907988381386542476030800645085074570103399188436920287696896563581308534974862825126261659871996419500914068845446470076449 : Int) * 549755813888 * 30105574897234498277719778531555570208024888675823540471213644773337607228644014342689981284062950912596527361744554602057529556992 := by decide +kernel
  have hBridge104 : (q11LiteralS005G037082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (12164622907988381386542476030800645085074570103399188436920287696896563581308534974862825126261659871996419500914068845446470076449) (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (15052787448617249138859889265777785104012444337911770235606822386668803614322007171344990642031475456298263680872277301028764778496 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (18576794942954850149736342050881105938413114750056770235315994646228715211488954200099751933600362360880174023617550000000 : Int) * (-2990227647 : Int) * (15052787448617249138859889265777785104012444337911770235606822386668803614322007171344990642031475456298263680872277301028764778496 : Int) = (-433975358055260787425653904384323153804521679945337884196629554472321003989716585033242565544480560786891309528065851284412890625 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 * 549755813888 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-433975358055260787425653904384323153804521679945337884196629554472321003989716585033242565544480560786891309528065851284412890625) (15052787448617249138859889265777785104012444337911770235606822386668803614322007171344990642031475456298263680872277301028764778496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (15052787448617249138859889265777785104012444337911770235606822386668803614322007171344990642031475456298263680872277301028764778496 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((9660241829 : Int) * 15052787448617249138859889265777785104012444337911770235606822386668803614322007171344990642031475456298263680872277301028764778496 + (-433975358055260787425653904384323153804521679945337884196629554472321003989716585033242565544480560786891309528065851284412890625 : Int) * 274877906944) * (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 : Int) = (6082311474409765286018949096992240379762421507198446291174558909793560552894572950472062386444415072147572300055971081420851130629 : Int) * 274877906944 * 15052787448617249138859889265777785104012444337911770235606822386668803614322007171344990642031475456298263680872277301028764778496 := by decide +kernel
  have hBridge114 : (q11LiteralS005G037082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (6082311474409765286018949096992240379762421507198446291174558909793560552894572950472062386444415072147572300055971081420851130629) (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 : Nat) := by decide +kernel
  have hInt116 : (-350002725616 : Int) * 963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 ≤ (-306668029814376047012894880484375523397010787266825968225645368529376918042558285472053435430221720432115673219190088813616431849727 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-306668029814376047012894880484375523397010787266825968225645368529376918042558285472053435430221720432115673219190088813616431849727 : Int) * 1099511627776 < ((-350002725616 : Int) + 1) * 963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G037082FS06.v.lo + (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-350002725616) 1099511627776 := root129_rdn_cert (-350002725616 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (240844599177875986221758228252444561664199109406588323769709158186700857829152114741519850272503607300772218893956436816460236455936 : Nat) := by decide +kernel
  have hInt120 : ((-350002725603 : Int) - 1) * 240844599177875986221758228252444561664199109406588323769709158186700857829152114741519850272503607300772218893956436816460236455936 < (-76667007451041420519432682398196496619807150561165566826999583352308965579519170484604109963073089161089479648599668839396903197031 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-76667007451041420519432682398196496619807150561165566826999583352308965579519170484604109963073089161089479648599668839396903197031 : Int) * 1099511627776 ≤ (-350002725603 : Int) * 240844599177875986221758228252444561664199109406588323769709158186700857829152114741519850272503607300772218893956436816460236455936 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G037082FS06.v.hi + (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-350002725603) 1099511627776 := root129_rup_cert (-350002725603 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 : Nat) := by decide +kernel
  have hInt124 : (6941791709 : Int) * 1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 ≤ (12164622907988381386542476030800645085074570103399188436920287696896563581308534974862825126261659871996419500914068845446470076449 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (12164622907988381386542476030800645085074570103399188436920287696896563581308534974862825126261659871996419500914068845446470076449 : Int) * 1099511627776 < ((6941791709 : Int) + 1) * 1926756793423007889774065826019556493313592875252706590157673265493606862633216917932158802180028858406177751151651494531681891647488 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G037082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (6941791709) 1099511627776 := root129_rdn_cert (6941791709 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 : Nat) := by decide +kernel
  have hInt128 : ((6941791733 : Int) - 1) * 963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 < (6082311474409765286018949096992240379762421507198446291174558909793560552894572950472062386444415072147572300055971081420851130629 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (6082311474409765286018949096992240379762421507198446291174558909793560552894572950472062386444415072147572300055971081420851130629 : Int) * 1099511627776 ≤ (6941791733 : Int) * 963378396711503944887032913009778246656796437626353295078836632746803431316608458966079401090014429203088875575825747265840945823744 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G037082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (6941791733) 1099511627776 := root129_rup_cert (6941791733 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 = (-2289207645745718236194557544561304604243402062320929918857760429589882298580754754789650999866131487350581672842939687201 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge134 : q11LiteralS005G037082FS06.c1 = q11LiteralS005G037082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (323639358754737033274952325949131704516647099122398273169759933956456214485727768924801249242055434711122646849815247275165117988413996801 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 = (323639358754737033274952325949131704516647099122398273169759933956456214485727768924801249242055434711122646849815247275165117988413996801 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS06.c1) - q11LiteralS005G037082FS06.c0) = q11LiteralS005G037082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 = (2653827848993550021390906007268729419773302107150967176473713520889816458784136314299964561942908908697167717659650000000 : Int) * 3504750190446444120923962738778857771310127418933382778336951133485139257815202505175254922833171546528642922842939687201 := by decide +kernel
  have hBridge142 : q11LiteralS005G037082FS06.s1 = q11LiteralS005G037082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-484360529333628367936380085495674401297489431665646237558135111805142301930018301511947703578302554138007280701332451183705871199600000000 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 = (-484360529333628367936380085495674401297489431665646237558135111805142301930018301511947703578302554138007280701332451183705871199600000000 : Int) * 582535455497371463695339637312884379358881027311564568810557306695172142047257243050441427710702757418933030677250422251245117988413996801 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G037082C) * q11LiteralS005G037082FS06.s1) - q11LiteralS005G037082FS06.s0) = q11LiteralS005G037082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-350002725616 : Int) * 68719476736 = (-21875170351 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G037082FS06.v.lo + (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G037082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-350002725603 : Int) * 1099511627776 = (-350002725603 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G037082FS06.v.hi + (q11LiteralS005G037082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G037082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (6941791709 : Int) * 1099511627776 = (6941791709 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G037082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G037082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (6941791733 : Int) * 1099511627776 = (6941791733 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G037082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G037082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G037082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
