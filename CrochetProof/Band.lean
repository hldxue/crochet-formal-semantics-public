import CrochetProof.Notation

namespace Crochet

inductive Seam where
  | straight | halfTwist
  deriving Repr, DecidableEq

/-- Width counts cells. Both short ends have width+1 vertices in a common
    physical left-to-right order (independent of crochet working direction). -/
def seamMate (width : Nat) (seam : Seam) (i : Fin (width + 1)) : Fin (width + 1) :=
  match seam with
  | .straight => i
  | .halfTwist => ⟨width - i.val, by omega⟩

theorem seamMate_involutive (w : Nat) (s : Seam) (i : Fin (w + 1)) :
    seamMate w s (seamMate w s i) = i := by
  cases s with
  | straight => rfl
  | halfTwist =>
    apply Fin.ext
    simp only [seamMate]
    have := i.isLt
    omega

/-- Travel along a longitudinal line and cross the seam zero or more times. -/
inductive Along (w : Nat) (s : Seam) (i : Fin (w + 1)) : Fin (w + 1) → Prop where
  | start : Along w s i i
  | lap {j} : Along w s i j → Along w s i (seamMate w s j)

/-- For a positive-width rectangle the longitudinal lines at 0 and w are
    the two long edges. This criterion tests whether a seam connects them. -/
theorem long_edges_connected_iff (w : Nat) (hw : 0 < w) (s : Seam) :
    Along w s 0 (Fin.last w) ↔ s = .halfTwist := by
  cases s with
  | straight =>
    have stays {i j : Fin (w + 1)} (h : Along w .straight i j) : i = j := by
      induction h with
      | start => rfl
      | lap _ ih => exact ih
    constructor
    · intro h
      have eqv := congrArg Fin.val (stays h)
      simp at eqv
      omega
    · intro h
      cases h
  | halfTwist =>
    constructor
    · intro _
      rfl
    · intro _
      have h : Along w .halfTwist 0 (seamMate w .halfTwist 0) := .lap .start
      have e : seamMate w .halfTwist 0 = Fin.last w := by
        apply Fin.ext
        simp [seamMate]
      rwa [e] at h

/-- A positive rectangle worked across its short dimension. -/
structure Strip where
  width : Nat
  rows : Nat
  width_pos : 0 < width
  rows_pos : 0 < rows

def Strip.pattern (p : Strip) : List Row :=
  List.replicate p.rows (.times p.width (.stitch .sc))

private theorem expand_sc_row (w : Nat) :
    expand (.times w (.stitch .sc)) = List.replicate w .sc := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp_all [expand, List.replicate_succ]

private theorem consumed_sc_row (w : Nat) :
    consumed (List.replicate w .sc) = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, consumed, Stitch.cost, ih, Nat.add_comm]

private theorem trace_sc_length (i w : Nat) :
    (traceFrom i (List.replicate w .sc)).length = w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, traceFrom, Stitch.parents, ih]

theorem Strip.pattern_valid (p : Strip) :
    ValidRows p.width (p.pattern.map expand) := by
  have rowsValid (h : Nat) :
      ValidRows p.width (List.replicate h (List.replicate p.width Stitch.sc)) := by
    induction h with
    | zero => trivial
    | succ h ih =>
      simp [List.replicate_succ, ValidRows, fits_iff_consumed, consumed_sc_row,
        trace_sc_length, ih]
  simpa [Strip.pattern, expand_sc_row] using rowsValid p.rows

def seamTable (w : Nat) (s : Seam) : List Nat :=
  List.ofFn fun i : Fin (w + 1) => (seamMate w s i).val

end Crochet
