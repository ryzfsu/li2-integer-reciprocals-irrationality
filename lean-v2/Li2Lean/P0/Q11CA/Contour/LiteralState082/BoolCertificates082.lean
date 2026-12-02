module
public import Init

public section

namespace Li2Lean.P0.Q11Data

theorem q11DecideTrue082 {p : Prop} [Decidable p] (hp : p) : decide p = true :=
  decide_eq_true hp

theorem q11DecideBranchTrue082 {g p : Prop} [Decidable g] [Decidable p]
    (hg : g) (hp : p) : (if g then decide p else true) = true :=
  (if_pos hg).trans (decide_eq_true hp)

theorem q11DecideBranchFalse082 {g p : Prop} [Decidable g] [Decidable p]
    (hg : ¬g) : (if g then decide p else true) = true :=
  if_neg hg

end Li2Lean.P0.Q11Data
