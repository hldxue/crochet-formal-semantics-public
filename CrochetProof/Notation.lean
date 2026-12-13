import CrochetProof.Core

namespace Crochet

/-- Structured written instructions for a single row. -/
inductive Row where
  | empty
  | stitch (s : Stitch)
  | seq (left right : Row)
  | times (count : Nat) (body : Row)
  deriving Repr, DecidableEq

def expand : Row → List Stitch
  | .empty => []
  | .stitch s => [s]
  | .seq a b => expand a ++ expand b
  | .times n r => (List.replicate n (expand r)).flatten

def spell : List Stitch → Row
  | [] => .empty
  | s :: ss => .seq (.stitch s) (spell ss)

def normalize (r : Row) : Row := spell (expand r)

@[simp] theorem expand_spell (ss : List Stitch) : expand (spell ss) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [spell, expand, ih]

@[simp] theorem expand_normalize (r : Row) : expand (normalize r) = expand r :=
  expand_spell _

theorem normalize_idempotent (r : Row) : normalize (normalize r) = normalize r := by
  unfold normalize
  rw [expand_spell]

theorem normal_eq_iff (r t : Row) :
    normalize r = normalize t ↔ expand r = expand t := by
  constructor
  · intro h
    simpa using congrArg expand h
  · exact congrArg spell

/-- Glyph stream in working order. Fork and merge are each a composite chart token. -/
inductive Glyph where
  | cross | fork | merge
  deriving Repr, DecidableEq

def glyph : Stitch → Glyph
  | .sc => .cross
  | .inc => .fork
  | .dec => .merge

def readGlyph : Glyph → Stitch
  | .cross => .sc
  | .fork => .inc
  | .merge => .dec

def chart : Row → List Glyph
  | .empty => []
  | .stitch s => [glyph s]
  | .seq a b => chart a ++ chart b
  | .times n r => (List.replicate n (chart r)).flatten

private theorem readCopies (n : Nat) (gs : List Glyph) :
    ((List.replicate n gs).flatten).map readGlyph =
      (List.replicate n (gs.map readGlyph)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem read_chart (r : Row) : (chart r).map readGlyph = expand r := by
  induction r with
  | empty => rfl
  | stitch s => cases s <;> rfl
  | seq a b ha hb => simp [chart, expand, ha, hb]
  | times n r ih => simp [chart, expand, readCopies, ih]

theorem chart_preserves (n : Nat) (r : Row) :
    evalRow n ((chart r).map readGlyph) = evalRow n (expand r) := by
  rw [read_chart]

theorem chart_preserves_rows (n : Nat) (rs : List Row) :
    runRows n (rs.map fun r => (chart r).map readGlyph) =
      runRows n (rs.map expand) := by
  simp only [read_chart]

theorem normalize_preserves (n : Nat) (r : Row) :
    evalRow n (expand (normalize r)) = evalRow n (expand r) := by
  rw [expand_normalize]

end Crochet
