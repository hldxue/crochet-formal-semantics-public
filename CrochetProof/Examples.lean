import CrochetProof.Band
import CrochetProof.Diagram

namespace Crochet.Examples
open Crochet

def strip : Strip := ⟨4, 6, by decide, by decide⟩
def stripRows := strip.pattern.map expand

-- The following examples are checked whenever the project builds.
example : ValidRows strip.width stripRows := by decide
example : (runRows strip.width stripRows).map List.length = some 6 := by decide
example : seamTable 4 .straight = [0, 1, 2, 3, 4] := by decide
example : seamTable 4 .halfTwist = [4, 3, 2, 1, 0] := by decide
example : Along 4 .halfTwist 0 (Fin.last 4) :=
  (long_edges_connected_iff 4 (by decide) _).2 rfl
example : ¬ Along 4 .straight 0 (Fin.last 4) := by
  rw [long_edges_connected_iff 4 (by decide)]
  decide

-- Same input width and output count, different actual parent lists.
def shaping : Row := .seq (.stitch .inc) (.stitch .dec)
def swapped : Row := .seq (.stitch .dec) (.stitch .inc)
example : evalRow 3 (expand shaping) = some [[0], [0], [1, 2]] := by decide
example : evalRow 3 (expand swapped) = some [[0, 1], [2], [2]] := by decide
example : (chart shaping).length = 2 := by decide
example : evalRow 3 [Stitch.sc, .sc] = none := by decide
example : evalRow 3 [Stitch.dec, .dec] = none := by decide
example : runRows 2 [[Stitch.dec], [.sc, .sc]] = none := by decide

def nested : Row := .times 2 (.times 2 (.stitch .sc))
example : normalize nested = normalize (.times 4 (.stitch .sc)) := by decide
example : normalize (.times 0 shaping) = .empty := by decide
example : runRows 0 [[]] = some [[]] := by decide

-- Independent readback from explicit chart geometry.
example : readMarks 3 0 0 (draw shaping) = some [(0, [0]), (1, [0]), (2, [1, 2])] := by decide
example : readDrawing 3 [draw shaping] ≠ readDrawing 3 [draw swapped] := by decide
-- A misplaced merge overlaps the fork's base. Total glyph count is unchanged.
example : readMarks 3 0 0 [⟨.fork, 0, 0⟩, ⟨.merge, 0, 2⟩] = none := by decide
example : readDrawing strip.width (strip.pattern.map draw) =
    (runRows strip.width stripRows).map (List.map (numberFrom 0)) :=
  drawing_preserves_structure strip.width strip.pattern

end Crochet.Examples
