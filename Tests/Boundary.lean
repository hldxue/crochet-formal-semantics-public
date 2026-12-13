import Cases.Bands

open Crochet Crochet.BandCases

example : boundaryAfterSeam strip.width straightMates = some [(0, 0), (4, 4)] := by decide
example : boundaryAfterSeam strip.width twistedMates = some [(0, 4), (4, 0)] := by decide
example : ValidRows strip.width (strip.pattern.map expand) := strip.pattern_valid

-- Mismatched ends, reused endpoint, out-of-range endpoint and adjacency violation.
example : boundaryComponents 4 [0, 1, 2, 3] = none := by decide
example : boundaryComponents 4 [0, 1, 2, 2, 4] = none := by decide
example : boundaryComponents 4 [0, 1, 2, 3, 5] = none := by decide
example : boundaryComponents 4 [0, 2, 1, 3, 4] = none := by decide
example : boundaryComponents 0 [0] = none := by decide
example : boundaryComponents 1 [0, 1] = some 2 := by decide
example : boundaryComponents 1 [1, 0] = some 1 := by decide

-- An edge that bridges previously separate components must merge both.
example : countEdgeComponents [(0, 1), (3, 4), (1, 4)] = 1 := by decide
