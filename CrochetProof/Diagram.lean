import CrochetProof.Notation

namespace Crochet

/-- Discrete coordinates. The two horizontal axes enumerate the previous row
    and the new row, respectively, both in the current working direction. -/
structure Mark where
  shape : Glyph
  base : Nat
  top : Nat
  deriving Repr, DecidableEq

abbrev Links := List (Nat × List Nat)

def numberFrom (top : Nat) : Trace → Links
  | [] => []
  | ps :: rest => (top, ps) :: numberFrom (top + 1) rest

def Glyph.baseSpan : Glyph → Nat
  | .cross | .fork => 1
  | .merge => 2

def Glyph.topSpan : Glyph → Nat
  | .cross | .merge => 1
  | .fork => 2

def place (base top : Nat) : List Glyph → List Mark
  | [] => []
  | g :: gs => ⟨g, base, top⟩ :: place (base + g.baseSpan) (top + g.topSpan) gs

def draw (r : Row) := place 0 0 (chart r)

/-- Read the marks directly. Each new vertex stores the incident lower
    vertices. Branches use the coordinates written in the drawing. -/
def Mark.links (m : Mark) : Links :=
  match m.shape with
  | .cross => [(m.top, [m.base])]
  | .fork => [(m.top, [m.base]), (m.top + 1, [m.base])]
  | .merge => [(m.top, [m.base, m.base + 1])]

def readMarks (width base top : Nat) : List Mark → Option Links
  | [] => if base = width then some [] else none
  | m :: ms =>
    if m.base = base ∧ m.top = top then
      (readMarks width (base + m.shape.baseSpan) (top + m.shape.topSpan) ms).map
        (fun tail => m.links ++ tail)
    else none

private theorem chart_eq_map (r : Row) : chart r = (expand r).map glyph := by
  have h := congrArg (List.map glyph) (read_chart r)
  have inverse : ∀ g : Glyph, glyph (readGlyph g) = g := by intro g; cases g <;> rfl
  simpa [List.map_map, Function.comp_def, inverse] using h

/-- The general offsets are essential when passing from a mark to its tail. -/
private theorem read_placed (ss : List Stitch) (w b t : Nat) :
    readMarks w b t (place b t (ss.map glyph)) =
      if b + consumed ss = w then some (numberFrom t (traceFrom b ss)) else none := by
  induction ss generalizing b t with
  | nil => simp [place, readMarks, consumed, traceFrom, numberFrom]
  | cons s rest ih =>
    cases s <;>
      simp [place, glyph, readMarks, Glyph.baseSpan, Glyph.topSpan, ih, consumed,
        Stitch.cost, traceFrom, Stitch.parents, numberFrom, Mark.links, Nat.add_assoc]
    all_goals split <;> simp_all [Nat.add_assoc]

/-- Main row theorem. The chart interpreter never calls readGlyph, expand,
    evalRow, or traceFrom. Coordinates and incidence lists are observed. -/
theorem draw_preserves (w : Nat) (r : Row) :
    readMarks w 0 0 (draw r) =
      (evalRow w (expand r)).map (numberFrom 0) := by
  simp [draw, chart_eq_map, read_placed, evalRow]

def readDrawing (width : Nat) : List (List Mark) → Option (List Links)
  | [] => some []
  | marks :: rows => do
    let edges ← readMarks width 0 0 marks
    let rest ← readDrawing edges.length rows
    return edges :: rest

private theorem numberFrom_length (t : Nat) (tr : Trace) :
    (numberFrom t tr).length = tr.length := by
  induction tr generalizing t with
  | nil => rfl
  | cons ps rest ih => simp [numberFrom, ih]

/-- Whole-pattern theorem. The outer list fixes row identity, the vertex ID
    fixes stitch order, and each ordered adjacency list fixes its parents. -/
theorem drawing_preserves_structure (w : Nat) (rows : List Row) :
    readDrawing w (rows.map draw) =
      (runRows w (rows.map expand)).map (List.map (numberFrom 0)) := by
  induction rows generalizing w with
  | nil => rfl
  | cons r rs ih =>
    cases he : evalRow w (expand r) with
    | none => simp [readDrawing, runRows, draw_preserves, he]
    | some tr =>
      simp [readDrawing, runRows, draw_preserves, he, numberFrom_length, ih]
      cases runRows tr.length (List.map expand rs) <;> rfl

end Crochet
