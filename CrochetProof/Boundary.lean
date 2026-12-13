import CrochetProof.Band

namespace Crochet

/-- Finite undirected graph represented by its edges. In this representation
    the vertices are exactly the endpoints of the listed edges. -/
def countEdgeComponents (edges : List (Nat × Nat)) : Nat :=
  let components := edges.foldl (fun parts (a, b) =>
    let (touching, disjoint) := parts.partition (fun part => part.contains a || part.contains b)
    ([a, b] ++ touching.flatten) :: disjoint) ([] : List (List Nat))
  components.length

/-- Verify that adjacent vertices of the first short edge map to adjacent
    vertices of the final short edge. -/
private def consecutive : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => (a + 1 == b || b + 1 == a) && consecutive (b :: rest)

/-- Each entry of mates names the final short-edge vertex joined to the
    corresponding initial short-edge vertex. A short edge has width+1 vertices.
    After gluing, the first short-edge positions label the seam classes.
    Each unsown long edge is contracted to one edge of the resulting graph. -/
def boundaryAfterSeam (width : Nat) (mates : List Nat) : Option (List (Nat × Nat)) := do
  if width == 0 || mates.length != width + 1 || mates.eraseDups.length != mates.length ||
      !mates.all (· ≤ width) || !consecutive mates then
    none
  else
    let left ← mates.idxOf? 0
    let right ← mates.idxOf? width
    return [(0, left), (width, right)]

def boundaryComponents (width : Nat) (mates : List Nat) : Option Nat :=
  (boundaryAfterSeam width mates).map countEdgeComponents

end Crochet
