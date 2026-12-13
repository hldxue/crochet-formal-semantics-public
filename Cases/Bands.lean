import CrochetProof.Boundary

namespace Crochet.BandCases

/-- Shared flat base for both charts. Physical edge indices start at zero. -/
def strip : Strip := ⟨4, 6, by decide, by decide⟩

def straightMates : List Nat := [0, 1, 2, 3, 4]

def twistedMates : List Nat := [4, 3, 2, 1, 0]

theorem cylinder_boundary : boundaryComponents strip.width straightMates = some 2 := by decide

theorem mobius_boundary : boundaryComponents strip.width twistedMates = some 1 := by decide

/-- The same observer distinguishes the two legal charts. -/
theorem wrong_seam_changes_boundary :
    boundaryComponents strip.width straightMates ≠ boundaryComponents strip.width twistedMates := by
  rw [cylinder_boundary, mobius_boundary]
  decide

end Crochet.BandCases
