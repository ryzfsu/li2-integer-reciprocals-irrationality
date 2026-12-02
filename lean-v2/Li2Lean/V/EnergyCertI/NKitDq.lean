/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.V.EnergyCertI.IEnergyEval

@[expose] public section

/-!
# `D_q` shard through a literal term table

`dEnc` sums 50 series terms; the kernel cost of checking the whole sum in one declaration grows
superlinearly with the number of terms.  Each term is checked in its own declaration against a literal
table entry (`dqTerm q D i = T.getD i zero`), and `dEnc_of_tab` replaces the 50 terms by the table:
same values, same enclosure, statement of every shard unchanged.
-/

namespace Li2Lean.V.EnergyCertI

open IK

/-- Term `i` of the `D_q` series exactly as written inside `dEnc`. -/
def dqTerm (q : Nat) (D : IData) (i : Nat) : IV :=
  smulQ ((if i % 2 = 0 then 1 else -1), (i + 1) * q ^ (i + 1))
    (mulI (momentI D.xp (i + 1)) (momentI D.vp (i + 1)))

/-- `dEnc` with the series terms read from a table. -/
def dEncT (md : Mode) (q : Nat) (D : IData) (T : List IV) : IV :=
  add (add (smulQ (qmul D.mx D.mv) (logQ md.ntl (Int.ofNat q, 1)))
      (sumI ((List.range 50).map fun i => T.getD i zero)))
    (fl (-(Int.ofNat (qmul D.mx D.mv).1.natAbs * Int.ofNat S)) (51 * q ^ 51 * (qmul D.mx D.mv).2),
     cl (Int.ofNat (qmul D.mx D.mv).1.natAbs * Int.ofNat S) (51 * q ^ 51 * (qmul D.mx D.mv).2))

theorem dEnc_of_tab (md : Mode) (q : Nat) (D : IData) (T : List IV)
    (h : ∀ i, i < 50 → dqTerm q D i = T.getD i zero) : dEnc md q D = dEncT md q D T := by
  have hm : ((List.range 50).map fun i =>
        smulQ ((if i % 2 = 0 then 1 else -1), (i + 1) * q ^ (i + 1))
          (mulI (momentI D.xp (i + 1)) (momentI D.vp (i + 1)))) =
      (List.range 50).map fun i => T.getD i zero :=
    List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))
  unfold dEnc dEncT
  rw [hm]

theorem energyShardOK_dq_of_tab (D : IData) (q : Nat) (lr : IV) (a b : Nat) (c : Int) (T : List IV)
    (h : ∀ i, i < 50 → dqTerm q D i = T.getD i zero)
    (hc : decide (c ≤ (neg (dEncT energyMode q D T)).1) = true) :
    energyShardOK D q lr .dq a b c = true := by
  unfold energyShardOK energyShard
  rw [dEnc_of_tab energyMode q D T h]
  exact hc

end Li2Lean.V.EnergyCertI

end
