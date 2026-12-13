import CrochetProof
import Cases.Bands

open Crochet Crochet.Examples

-- 在 VS Code 中把光标放在 #eval 上，在 Lean Infoview 里读结果。
#eval expand shaping
#eval chart shaping
#eval evalRow 3 (expand shaping)
#eval evalRow 3 (expand swapped)
#eval evalRow 2 (expand shaping)    -- 把 2 改成 3，再看结果
#eval decide (ValidRows strip.width stripRows)
#eval seamTable 4 .halfTwist

-- 两种书写形式何时给出相同的规范形？
#check normal_eq_iff
-- 下面两行显示同一行的离散图解及从落点读出的结构。
#eval draw shaping
#eval readMarks 3 0 0 (draw shaping)
#eval readMarks 3 0 0 (draw swapped)
#eval readMarks 3 0 0 [⟨.fork, 0, 0⟩, ⟨.merge, 0, 2⟩]

-- 把光标放在定理名上，按 F12 查看完整归纳证明。
example (w : Nat) (rows : List Row) :
    readDrawing w (rows.map draw) =
    (runRows w (rows.map expand)).map (List.map (numberFrom 0)) :=
  drawing_preserves_structure w rows

-- Same flat strip, different explicit seam pairings.
#eval boundaryComponents BandCases.strip.width BandCases.straightMates
#eval boundaryComponents BandCases.strip.width BandCases.twistedMates
