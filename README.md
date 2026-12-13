![Formal Semantics of Crochet Patterns in Lean 4. A strip forms stitch by stitch, twists, and closes into a Möbius band.](docs/banner.gif)

![Lean version, checked declarations, sorry tokens and Lean lines](docs/metrics.svg)

**What must a crochet chart preserve when it translates a written pattern?** Two rows can have identical stitch counts and attach to different stitches. Two bands can use exactly the same fabric and have different numbers of boundary components. This project uses Lean 4 to identify what a translation must remember and to prove when it does.

[Run the examples](#run-the-examples) · [Proofs](#checked-results)

## One strip, two seams

Take a strip four stitches wide and six rows long. Label the five vertices on each short edge from 0 to 4 in the same physical direction. Only the pairing of those vertices changes.

| Cylindrical band | Möbius band |
|:---:|:---:|
| ![Rotating cylinder with separate red and gold boundary loops](docs/cylinder.gif) | ![Rotating Möbius band with one continuous red boundary loop](docs/mobius.gif) |
| Straight seam · `[0, 1, 2, 3, 4]` | Reversed seam · `[4, 3, 2, 1, 0]` |
| **2 components** · `some 2` | **1 component** · `some 1` |

Follow the red edge. On the cylinder it returns to its starting point after one circuit. On the Möbius band the first circuit leads to the opposite long edge. A second circuit completes the loop.

Both seam tables pass the validity checks. A translator could therefore produce a valid chart and still change the boundary count. The [Lean examples](Cases/Bands.lean) capture this failure in `wrong_seam_changes_boundary`.

<details>
<summary>Show the two checked boundary calculations</summary>

```lean
theorem cylinder_boundary : boundaryComponents strip.width straightMates = some 2 := by decide

theorem mobius_boundary : boundaryComponents strip.width twistedMates = some 1 := by decide
```

The [boundary model](CrochetProof/Boundary.lean) represents each long edge by a single graph edge, identifies endpoints according to the seam table, and counts components while retaining loops and parallel edges. The animations illustrate the geometry. The calculations above concern the two finite graphs. General correctness of the counter and a continuous realization theorem remain open.

</details>

## What a stitch count misses

Number the input stitches from zero in working order. A single crochet consumes one stitch and produces one. An increase produces two from one, and a decrease joins two into one. Each entry below lists the input stitches supporting a particular output.

| Instructions | Output 0 | Output 1 | Output 2 |
|---|---|---|---|
| Increase, decrease | `[0]` | `[0]` | `[1, 2]` |
| Decrease, increase | `[0, 1]` | `[2]` | `[2]` |

Both rows consume three stitches and produce three. Only the first row attaches its first two outputs to the same input. This **ordered incidence** is what the prototype recovers independently from written instructions and chart marks.

## Research questions

### Decidability

For a finite pattern $p$, can a terminating checker decide exactly when $p$ is legal? The row checker requires exact coverage of the preceding row. It rejects both an attempt to work beyond the available stitches and a row that leaves input stitches unused. The planned language adds chains, turns and seams to the legality specification.

### Semantic preservation

One interpreter expands written instructions and executes them. A second reads the attachment points of discrete chart marks. The following statement from [StartHere.lean](StartHere.lean) expresses their agreement for every initial width and list of prototype rows.

```lean
example (w : Nat) (rows : List Row) :
    readDrawing w (rows.map draw) =
    (runRows w (rows.map expand)).map (List.map (numberFrom 0)) :=
  drawing_preserves_structure w rows
```

Equality includes agreement on failure. On success, the chart reader recovers the ordered attachments after numbering each row’s outputs from zero.

Rows use working order, while the seam tables use physical order. The current preservation theorem covers ordered row incidence. The boundary examples are checked separately.

### Normalization

Sequences and finite repetitions can encode the same row in different ways. The [notation module](CrochetProof/Notation.lean) proves that normalization preserves the row semantics and that normalizing twice gives the same result as normalizing once. Extending these results to systematic renumbering is part of the research plan.

## Checked results

| Lean declaration | Scope |
|---|---|
| [`runRows_success_iff`](CrochetProof/Core.lean) | Successful execution exactly when the coverage specification holds |
| [`normalize_preserves`, `normalize_idempotent`](CrochetProof/Notation.lean) | Semantic invariance and idempotence for row notation |
| [`drawing_preserves_structure`](CrochetProof/Diagram.lean) | Ordered row incidence across the two interpreters |
| [`long_edges_connected_iff`](CrochetProof/Band.lean) | Long-edge connectivity for positive width in the abstract seam model |
| [`cylinder_boundary`, `mobius_boundary`, `wrong_seam_changes_boundary`](Cases/Bands.lean) | Concrete counts and their inequality on the same strip |

The model abstracts from yarn tension, elasticity and physical deformation.

## Run the examples

Install [Lean and Lake](https://lean-lang.org/getting-started/) with Elan. The repository pins Lean 4.19.0 and uses its standard library. From a terminal, run

```sh
git clone https://github.com/hldxue/crochet-formal-semantics-public.git
cd crochet-formal-semantics-public
lake build
lake exe crochetDemo
lake env lean StartHere.lean
```

The final two evaluations return `some 2` and `some 1`. In VS Code, open [StartHere.lean](StartHere.lean) with the Lean 4 extension. Change the initial width of `evalRow 2 (expand shaping)` to 3 and inspect the result in Infoview. Use F12 on a theorem name to jump to its proof.

[Row examples](CrochetProof/Examples.lean) include shifted chart marks. [Boundary tests](Tests/Boundary.lean) cover repeated, nonadjacent, mismatched and out-of-range endpoints.
