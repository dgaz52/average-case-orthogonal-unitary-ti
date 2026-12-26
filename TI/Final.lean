/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1666

@[expose] public section
set_option linter.all false

-- Module 1686/1686: Mathproof.Meta.Problem18RootClosure20261004
section
/-!
# Problem 1.8: unconditional closure of the frozen all-format root

`Problem18AllFormatRoot20260930.AllFormatRoot` from
the P36 recognizer, the P38 source conclusions, the P37 host machine, and the two
dimension-uniform pair-decision programs `boundary` and `large`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18RootClosure20261004

theorem allFormatRoot : Mathproof.Problem18AllFormatRoot20260930.AllFormatRoot :=
  Mathproof.Problem18RootFromBoundary20261004.root_of_boundary
    Mathproof.Problem18PairBoundaryAsmProgram20261004.boundary

end Mathproof.Problem18RootClosure20261004
end

