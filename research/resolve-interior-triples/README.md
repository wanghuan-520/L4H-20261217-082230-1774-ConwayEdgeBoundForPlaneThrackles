# Removing interior multiple crossings from a plane thrackle

For every drawing satisfying the frozen predicate `drawing30 p a b c`, the theorem
`ConwayThrackle.drawing_can_avoid_interior_triples` constructs another drawing
with the same endpoint maps `a` and `b`. Away from the vertex set of the new
drawing, at most two distinct edges pass through each point.

A uniform shear makes all crossing tangents nonvertical. The finite event set
allows mutually disjoint isolating disks around the crossings to be resolved.
Within each disk the affected arcs are smooth graphs with distinct slopes. Small
vertical offsets and smooth cutoffs separate their crossings while preserving
one transverse meeting per pair and leaving all edges unchanged outside their
local regions. The local replacement theorem combines these changes and
preserves the full drawing predicate. The remaining step for the finite search
is to extract and verify the combinatorial data from drawings in this form. The
general edge inequality is open.

The initial local splitting argument and the global compatibility question are
recorded in the [upstream discussion](https://github.com/lean4human/L4H-20261217-082230-1774-ConwayEdgeBoundForPlaneThrackles/issues/2#issuecomment-7801902493).

## Replay

From this checkout, run `bash research/resolve-interior-triples/replay.sh`
with Lean and Lake selected through the pinned toolchain. The script uses the
frozen target and the tracked environment manifest, including Lean 4.35.0 and
mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The expected axiom
list for the main theorem is `propext`, `Classical.choice`, and `Quot.sound`.

The original Lean modules and this explanation are available under CC BY 4.0.
