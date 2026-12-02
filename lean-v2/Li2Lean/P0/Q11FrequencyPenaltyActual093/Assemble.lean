/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Kit
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Chunk000
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Chunk008
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Chunk016
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Chunk024
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Chunk032
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Chunk040

@[expose] public section
namespace Li2Lean.P0.Q11Data.TailSplit093
open Li2Lean.F_L8 Li2Lean.P0.CA.Receipt

theorem c040 :
    (q11FrequencyTailCells.drop 40).all q11CellCheckZ = true :=
  g040

theorem c032 :
    (q11FrequencyTailCells.drop 32).all q11CellCheckZ = true :=
  all_drop_splice093 q11FrequencyTailCells q11CellCheckZ 32 8 g032 c040

theorem c024 :
    (q11FrequencyTailCells.drop 24).all q11CellCheckZ = true :=
  all_drop_splice093 q11FrequencyTailCells q11CellCheckZ 24 8 g024 c032

theorem c016 :
    (q11FrequencyTailCells.drop 16).all q11CellCheckZ = true :=
  all_drop_splice093 q11FrequencyTailCells q11CellCheckZ 16 8 g016 c024

theorem c008 :
    (q11FrequencyTailCells.drop 8).all q11CellCheckZ = true :=
  all_drop_splice093 q11FrequencyTailCells q11CellCheckZ 8 8 g008 c016

theorem c000 :
    (q11FrequencyTailCells.drop 0).all q11CellCheckZ = true :=
  all_drop_splice093 q11FrequencyTailCells q11CellCheckZ 0 8 g000 c008

theorem all_check : q11FrequencyTailCells.all q11CellCheckZ = true := by
  exact c000

end Li2Lean.P0.Q11Data.TailSplit093
end
