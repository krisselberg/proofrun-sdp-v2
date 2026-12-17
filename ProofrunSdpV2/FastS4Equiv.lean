module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastS4Equiv
  =========================
  Range-sharded bridge for `checkBasisRowsEquiv` so large S4-equivariant blocks
  (e.g. `dim = 1040`) can verify `checkBlockS4Equiv` in parallel row chunks
  inside Lean's kernel without changing any downstream API.
-/

public import ProofrunSdpV2.AssemblyBridge

@[expose] public section

namespace ProofrunSdpV2

def checkBasisRowsRange (perm : MonKey6 → MonKey6) (npre lo : Nat) (d : Int)
    (ρ : Nat → Nat → Int) (basis : Nat → Nat → SparseIntPoly) : Nat → Bool
  | 0 => true
  | k + 1 =>
    checkBasisRowsEquiv.checkParts perm npre d ρ basis (lo + k) npre &&
    checkBasisRowsRange perm npre lo d ρ basis k

theorem checkBasisRowsEquiv_step (perm : MonKey6 → MonKey6) (npre lo k : Nat) (d : Int)
    (ρ : Nat → Nat → Int) (basis : Nat → Nat → SparseIntPoly)
    (hlo : checkBasisRowsEquiv.checkRows perm npre d ρ basis lo = true)
    (hrng : checkBasisRowsRange perm npre lo d ρ basis k = true) :
    checkBasisRowsEquiv.checkRows perm npre d ρ basis (lo + k) = true := by
  induction k with
  | zero => simpa using hlo
  | succ k ih =>
    unfold checkBasisRowsRange at hrng
    have hsp := Bool.and_eq_true _ _ |>.mp hrng
    rw [show lo + (k + 1) = (lo + k) + 1 by omega]
    unfold checkBasisRowsEquiv.checkRows
    exact Bool.and_eq_true _ _ |>.mpr ⟨hsp.1, ih hsp.2⟩

theorem checkBasisRowsEquiv_of_checkRows (perm : MonKey6 → MonKey6) (npre s : Nat) (d : Int)
    (ρ : Nat → Nat → Int) (basis : Nat → Nat → SparseIntPoly)
    (h : checkBasisRowsEquiv.checkRows perm npre d ρ basis s = true) :
    checkBasisRowsEquiv perm npre s d ρ basis = true := h

end ProofrunSdpV2
end
