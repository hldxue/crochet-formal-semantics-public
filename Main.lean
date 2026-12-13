import CrochetProof
import Cases.Bands

open Crochet Crochet.Examples

def main : IO Unit := do
  IO.println s!"符号图解的连接 = {repr (readMarks 3 0 0 (draw shaping))}"
  IO.println s!"文字图解的连接 = {repr ((evalRow 3 (expand shaping)).map (numberFrom 0))}"
  IO.println s!"4 针 × 6 行，合法 = {decide (ValidRows strip.width stripRows)}"
  IO.println s!"加针、减针的落针记录 = {repr (evalRow 3 (expand shaping))}"
  IO.println s!"减针、加针的落针记录 = {repr (evalRow 3 (expand swapped))}"
  IO.println s!"3 个底针上做两次减针 = {repr (evalRow 3 [.dec, .dec])}"
  IO.println s!"直缝顶点配对 = {seamTable strip.width .straight}"
  IO.println s!"半扭转顶点配对 = {seamTable strip.width .halfTwist}"
  IO.println s!"直缝边界分支 = {repr (boundaryComponents BandCases.strip.width BandCases.straightMates)}"
  IO.println s!"半扭转边界分支 = {repr (boundaryComponents BandCases.strip.width BandCases.twistedMates)}"
