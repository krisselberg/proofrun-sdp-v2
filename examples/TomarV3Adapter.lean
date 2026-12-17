/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 Kristoffer Selberg / ProofRun Contributors

  examples/TomarV3Adapter.lean
  ============================
  Optional standalone adapter (outside default `lake build` roots) connecting
  upstream Tomar v3 (`tejasvi/kissing-numbers-lasserre`, release `v3`)
  `Cos13.ZonalPSD 6 Cos13.cfg676` to
  `ProofrunSdpV2.ZonalPSD 6 ProofrunSdpV2.A6Cos13.cfg6_cos13`.

  Requires Tomar v3's unmodified `Cos13Core/{Comb,Zonal,ZonalData6x14,Cfg676}.lean`,
  `Cos13/Statement.lean`, and `Cos13/V2/Statement.lean` compiled on Lean 4.36.0
  and available on `LEAN_PATH`, together with `ProofrunSdpV2.HoulbergBridge`.

  This file establishes only the implication from `Cos13.ZonalPSD 6 Cos13.cfg676`;
  it does not prove the 6D zonal-positivity premise itself.
-/
import Cos13.V2.Statement
import Cos13Core.Cfg676
import ProofrunSdpV2.HoulbergBridge

namespace TomarV3Adapter

private def convert (t : Cos13.ZTerm) : TomarCompat.ZTerm :=
  ⟨t.e, t.num, t.den⟩

private def entry (e : (Nat × Nat × Nat × Nat) × List Cos13.ZTerm) :=
  (e.1, e.2.map convert)

private theorem lookup (xs : List ((Nat × Nat × Nat × Nat) × List Cos13.ZTerm))
    (l : Nat × Nat) (i j : Nat) :
    TomarCompat.zonalFile (xs.map entry) l i j =
      (Cos13.zonalFile xs l i j).map convert := by
  unfold TomarCompat.zonalFile Cos13.zonalFile
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (x.1 == (l.1, l.2, i, j)) with
    | false =>
      simp only [List.map_cons, List.find?_cons, entry, h]
      exact ih
    | true =>
      simp only [List.map_cons, List.find?_cons, entry, h]
      rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem sameTable :
    TomarCompat.cfg676.table = Cos13.cfg676.table.map entry := by
  decide +kernel

private theorem sameEval (l : ℕ × ℕ) (a b : ℕ) (u : Fin 6 → ℝ) :
    TomarCompat.evalZonal TomarCompat.cfg676 l a b u =
      Cos13.evalZonal Cos13.cfg676 l a b u := by
  unfold TomarCompat.evalZonal Cos13.evalZonal
  simp only [sameTable, lookup, List.map_map]
  rfl

private theorem sameValue (l : ℕ × ℕ) (I J : List (EuclideanSpace ℝ (Fin 6))) (a b : ℕ × ℕ) :
    TomarCompat.zhat TomarCompat.cfg676 l I J a b =
      Cos13.zhat Cos13.cfg676 l I J a b := by
  unfold TomarCompat.zhat Cos13.zhat
  rw [sameEval]
  rfl

theorem fromUpstream (h : Cos13.ZonalPSD 6 Cos13.cfg676) :
    ProofrunSdpV2.ZonalPSD 6 ProofrunSdpV2.A6Cos13.cfg6_cos13 := by
  apply ProofrunSdpV2.HoulbergBridge.transport676
  intro l hl F hF y
  simp only [sameValue]
  exact h l hl F hF y

#print axioms fromUpstream
end TomarV3Adapter
