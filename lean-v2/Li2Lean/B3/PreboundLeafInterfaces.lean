/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Cycle-safe interfaces for the actual signed-V S0 transfer leaves.

The construction-bound carrier declarations now live in `B3.S0Actual`.
This file remains as a compatibility import for downstream users that still
refer to the historical module path.
-/

public import Li2Lean.B3.S0Actual

@[expose] public section


namespace Li2Lean.B3

noncomputable section
end
end Li2Lean.B3

end
