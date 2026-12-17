module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastBuckets
  =========================
  Row-slice-sharded kernel-proved bridge for `checkBucketsMatchBasis`.
  Proves the EXACT original `checkBucketsMatchBasis s g4Buckets basis = true`
  proposition from parallel `width`-row slices (`bucketsToRowSlice`), cutting
  kernel array-copy work by `(s / width)^2` (~256x) with zero downstream API changes.
-/

public import ProofrunSdpV2.AssemblyBridge

@[expose] public section

namespace ProofrunSdpV2

private def rawBucketRow (g4Buckets : List (Nat × List G4MonEntry)) (row : Nat) : SparseIntPoly :=
  g4Buckets.foldl (fun acc (g4Key, entries) =>
    entries.foldl (fun acc2 (e0, e1, colP) =>
      let mk := mkG4MonKey g4Key e0 e1
      colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) acc) []

/-- Build a compact `width`-element row array covering rows `[lo, lo + width)`. -/
def bucketsToRowSlice (lo width : Nat) (g4Buckets : List (Nat × List G4MonEntry)) : Array SparseIntPoly :=
  g4Buckets.foldl (fun arr (g4Key, entries) =>
    entries.foldl (fun arr2 (e0, e1, colP) =>
      let mk := mkG4MonKey g4Key e0 e1
      colP.foldl (fun arr3 (r, c) =>
        if h : lo ≤ r ∧ r - lo < arr3.size then
          arr3.set (r - lo) ((mk, c) :: arr3[r - lo]) h.2
        else arr3) arr2) arr)
    (Array.replicate width [])

private theorem bucketsToRowArray_getD_eq_raw (s : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (row : Nat) (hrow : row < s) :
    (bucketsToRowArray s g4Buckets).getD row [] = rawBucketRow g4Buckets row := by
  have hcol : ∀ (mk : MonKey6) (colP : List (Nat × Int)) (arr : Array SparseIntPoly),
      arr.size = s →
      (colP.foldl (fun a (r, c) => if h : r < a.size then a.set r ((mk, c) :: a[r]) h else a) arr).size = s ∧
      (colP.foldl (fun a (r, c) => if h : r < a.size then a.set r ((mk, c) :: a[r]) h else a) arr).getD row [] =
        colP.foldl (fun acc (r, c) => if r == row then (mk, c) :: acc else acc) (arr.getD row []) := by
    intro mk colP
    induction colP with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨r, c⟩
      simp only [List.foldl_cons]
      by_cases hr : r < arr.size
      · simp only [hr, ↓reduceDIte]
        have hs' : (arr.set r ((mk, c) :: arr[r]) hr).size = s := by simp [hs]
        have hstep := ih (arr.set r ((mk, c) :: arr[r]) hr) hs'
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        congr 1
        by_cases heq : r = row
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Array.getD]
          simp [hr]
        · have hbf : (r == row) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Array.getD]
          have hrow_arr : row < arr.size := hs ▸ hrow
          simp [hrow_arr, Array.getElem_set_ne hr hrow_arr heq]
      · simp only [hr, ↓reduceDIte]
        have hstep := ih arr hs
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        have hne : r ≠ row := fun h => hr (by omega)
        have hbf : (r == row) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hent : ∀ (g4Key : Nat) (entries : List G4MonEntry) (arr : Array SparseIntPoly),
      arr.size = s →
      (entries.foldl (fun arr2 (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun arr3 (r, c) =>
          if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr).size = s ∧
      (entries.foldl (fun arr2 (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun arr3 (r, c) =>
          if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr).getD row [] =
        entries.foldl (fun acc2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) (arr.getD row []) := by
    intro g4Key entries
    induction entries with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨e0, e1, colP⟩
      simp only [List.foldl_cons]
      have h1 := hcol (mkG4MonKey g4Key e0 e1) colP arr hs
      have h2 := ih _ h1.1
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
  have hbk : ∀ (bs : List (Nat × List G4MonEntry)) (arr : Array SparseIntPoly),
      arr.size = s →
      (bs.foldl (fun arr (g4Key, entries) =>
        entries.foldl (fun arr2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun arr3 (r, c) =>
            if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr) arr).size = s ∧
      (bs.foldl (fun arr (g4Key, entries) =>
        entries.foldl (fun arr2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun arr3 (r, c) =>
            if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr) arr).getD row [] =
        bs.foldl (fun acc (g4Key, entries) =>
          entries.foldl (fun acc2 (e0, e1, colP) =>
            let mk := mkG4MonKey g4Key e0 e1
            colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) acc) (arr.getD row []) := by
    intro bs
    induction bs with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨g4Key, entries⟩
      simp only [List.foldl_cons]
      have h1 := hent g4Key entries arr hs
      have h2 := ih _ h1.1
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
  have hinit : (Array.replicate s ([] : SparseIntPoly)).size = s := by simp
  have hinit_get : (Array.replicate s ([] : SparseIntPoly)).getD row [] = [] := by
    simp [Array.getD, hrow]
  have hres := (hbk g4Buckets (Array.replicate s []) hinit).2
  rw [hinit_get] at hres
  exact hres

private theorem bucketsToRowSlice_getD_eq_raw (lo width : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (row : Nat) (hlo : lo ≤ row) (hhi : row < lo + width) :
    (bucketsToRowSlice lo width g4Buckets).getD (row - lo) [] = rawBucketRow g4Buckets row := by
  have hidx : row - lo < width := by omega
  have hcol : ∀ (mk : MonKey6) (colP : List (Nat × Int)) (arr : Array SparseIntPoly),
      arr.size = width →
      (colP.foldl (fun a (r, c) => if h : lo ≤ r ∧ r - lo < a.size then a.set (r - lo) ((mk, c) :: a[r - lo]) h.2 else a) arr).size = width ∧
      (colP.foldl (fun a (r, c) => if h : lo ≤ r ∧ r - lo < a.size then a.set (r - lo) ((mk, c) :: a[r - lo]) h.2 else a) arr).getD (row - lo) [] =
        colP.foldl (fun acc (r, c) => if r == row then (mk, c) :: acc else acc) (arr.getD (row - lo) []) := by
    intro mk colP
    induction colP with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨r, c⟩
      simp only [List.foldl_cons]
      by_cases hr : lo ≤ r ∧ r - lo < arr.size
      · split; swap; · contradiction
        have hs' : (arr.set (r - lo) ((mk, c) :: arr[r - lo]) hr.2).size = width := by simp [hs]
        have hstep := ih (arr.set (r - lo) ((mk, c) :: arr[r - lo]) hr.2) hs'
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        congr 1
        by_cases heq : r = row
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Array.getD]
          simp [hr.2]
        · have hbf : (r == row) = false := beq_false_of_ne heq
          have hne_idx : r - lo ≠ row - lo := by omega
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Array.getD]
          have hrow_arr : row - lo < arr.size := hs ▸ hidx
          simp [hrow_arr, Array.getElem_set_ne hr.2 hrow_arr hne_idx]
      · split; · contradiction
        have hstep := ih arr hs
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        have hne : r ≠ row := fun h => hr ⟨by omega, by omega⟩
        have hbf : (r == row) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hent : ∀ (g4Key : Nat) (entries : List G4MonEntry) (arr : Array SparseIntPoly),
      arr.size = width →
      (entries.foldl (fun arr2 (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun arr3 (r, c) =>
          if h : lo ≤ r ∧ r - lo < arr3.size then arr3.set (r - lo) ((mk, c) :: arr3[r - lo]) h.2 else arr3) arr2) arr).size = width ∧
      (entries.foldl (fun arr2 (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun arr3 (r, c) =>
          if h : lo ≤ r ∧ r - lo < arr3.size then arr3.set (r - lo) ((mk, c) :: arr3[r - lo]) h.2 else arr3) arr2) arr).getD (row - lo) [] =
        entries.foldl (fun acc2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) (arr.getD (row - lo) []) := by
    intro g4Key entries
    induction entries with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨e0, e1, colP⟩
      simp only [List.foldl_cons]
      have h1 := hcol (mkG4MonKey g4Key e0 e1) colP arr hs
      have h2 := ih _ h1.1
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
  have hbk : ∀ (bs : List (Nat × List G4MonEntry)) (arr : Array SparseIntPoly),
      arr.size = width →
      (bs.foldl (fun arr (g4Key, entries) =>
        entries.foldl (fun arr2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun arr3 (r, c) =>
            if h : lo ≤ r ∧ r - lo < arr3.size then arr3.set (r - lo) ((mk, c) :: arr3[r - lo]) h.2 else arr3) arr2) arr) arr).size = width ∧
      (bs.foldl (fun arr (g4Key, entries) =>
        entries.foldl (fun arr2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun arr3 (r, c) =>
            if h : lo ≤ r ∧ r - lo < arr3.size then arr3.set (r - lo) ((mk, c) :: arr3[r - lo]) h.2 else arr3) arr2) arr) arr).getD (row - lo) [] =
        bs.foldl (fun acc (g4Key, entries) =>
          entries.foldl (fun acc2 (e0, e1, colP) =>
            let mk := mkG4MonKey g4Key e0 e1
            colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) acc) (arr.getD (row - lo) []) := by
    intro bs
    induction bs with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨g4Key, entries⟩
      simp only [List.foldl_cons]
      have h1 := hent g4Key entries arr hs
      have h2 := ih _ h1.1
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
  have hinit : (Array.replicate width ([] : SparseIntPoly)).size = width := by simp
  have hinit_get : (Array.replicate width ([] : SparseIntPoly)).getD (row - lo) [] = [] := by
    simp [Array.getD, hidx]
  have hres := (hbk g4Buckets (Array.replicate width []) hinit).2
  rw [hinit_get] at hres
  exact hres

/-- Check bucket-to-basis agreement on row slice `[lo, lo + width)` using a `width`-element array. -/
def checkBucketsSlice (lo width : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (basis : Nat → SparseIntPoly) : Bool :=
  let arr := bucketsToRowSlice lo width g4Buckets
  let rec loop : Nat → Bool
    | 0 => true
    | k + 1 => sparsePolyEq (normalizePoly (arr.getD k [])) (normalizePoly (basis (lo + k))) && loop k
  loop width

theorem checkBucketsSlice_step (s lo width : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (basis : Nat → SparseIntPoly)
    (hbound : lo + width ≤ s)
    (hlo : checkBucketsMatchBasis.loop basis (bucketsToRowArray s g4Buckets) lo = true)
    (hsl : checkBucketsSlice lo width g4Buckets basis = true) :
    checkBucketsMatchBasis.loop basis (bucketsToRowArray s g4Buckets) (lo + width) = true := by
  unfold checkBucketsSlice at hsl
  have haux : ∀ k, k ≤ width →
      checkBucketsSlice.loop lo basis (bucketsToRowSlice lo width g4Buckets) k = true →
      checkBucketsMatchBasis.loop basis (bucketsToRowArray s g4Buckets) (lo + k) = true := by
    intro k
    induction k with
    | zero => intro _ _; simpa using hlo
    | succ m ih =>
      intro hm hloop
      unfold checkBucketsSlice.loop at hloop
      have hsp := Bool.and_eq_true _ _ |>.mp hloop
      rw [show lo + (m + 1) = (lo + m) + 1 by omega]
      unfold checkBucketsMatchBasis.loop
      refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ih (by omega) hsp.2⟩
      have hrow_eq : (bucketsToRowArray s g4Buckets).getD (lo + m) [] =
          (bucketsToRowSlice lo width g4Buckets).getD m [] := by
        rw [bucketsToRowArray_getD_eq_raw s g4Buckets (lo + m) (by omega)]
        have h2 := bucketsToRowSlice_getD_eq_raw lo width g4Buckets (lo + m) (by omega) (by omega)
        simpa [Nat.add_sub_cancel_left] using h2.symm
      rw [hrow_eq]
      exact hsp.1
  exact haux width (le_refl width) hsl

theorem checkBucketsMatchBasis_of_loop (s : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (basis : Nat → SparseIntPoly)
    (h : checkBucketsMatchBasis.loop basis (bucketsToRowArray s g4Buckets) s = true) :
    checkBucketsMatchBasis s g4Buckets basis = true := h

end ProofrunSdpV2
end
